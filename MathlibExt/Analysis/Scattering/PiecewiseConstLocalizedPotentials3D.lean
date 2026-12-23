/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D
public import MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D

/-!
# Lipschitz Stability for Curved Pieces via Localized Potentials (AH68S, rung R3e)

The earlier rungs (`PiecewiseConstHiddenBlock3D`, `PiecewiseConstBoxPartition3D`) peel pieces off
the cube from the outside in, so they need pieces that are boxes. Here Harrach's definiteness
condition is proved with **localized potentials for a piecewise-constant background** (Gebauer),
so the pieces may be curved (balls, any closed inclusion with connected exterior).

1. **Runge approximation through a chain, for a general outer region** (`runge_density_vchain`).
   `RungeOuterSupport3D.runge_density` approximates, on `Q_L \ V`, every `v` that is `A`-harmonic
   off the outer region `V`, but needs `A = 1` on `V`. Here `V` only needs to be covered by a chain
   (`VChain`) of open preconnected sets inside `V`, starting outside the cube, on each of which `A`
   is a nonzero constant off what is already reached. The interface step is
   `PiecewiseConstChainRunge3D.ae_zext_zero_spread`.
2. **A target potential for a constant piece** (`isHarmonicOffOuter_targetPot_const`):
   `OuterSupportMonotonicity3D.targetPot` (a bump times a linear function on a ball) is
   `A`-harmonic off any outer region containing the annulus `r < |x - x₀| < 4r`, when
   `A = c · I` on `B̄(x₀, 3r)`.
3. **Localizing regions give definiteness** (`harrachDefinite_of_localizing`). If for every
   nonempty set `K` of labels some `j ∈ K` has a localizing region (`IsLocalizing`: a ball inside
   piece `j`, and an outer region around it that avoids the other pieces of `K` and is covered by a
   chain), then `HarrachDefinite` holds, so `pc_lipschitz_stability_of_definite` applies.
4. **Inclusions** (`pc_lipschitz_stability_inclusion_3D_H1`): a closed inclusion `D` in the open
   cube, containing a ball, with `B(0, 2L) \ D` preconnected and a ball of the cube outside `D`;
   and the **ball inclusion** (`ballInclusion_lipschitz_stability_3D_H1`) with no hypotheses.

**Attribution.** B. Harrach, *Uniqueness and Lipschitz stability in electrical impedance tomography
with finitely many electrodes*, Inverse Problems 35 (2019) 024005, Lemma 2.11 (definiteness via
localized potentials); B. Gebauer, *Localized potentials in electrical impedance tomography*,
Inverse Probl. Imaging 2 (2008) 251–269 (localized potentials).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstLocalizedPotentials3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D
open MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D
open MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: Runge approximation through a chain, for a general outer region -/

section VChain

/-- Sets reached from the exterior of `Q_L` by a chain of open preconnected sets lying (a.e. in
`Q_L`) in the outer region `V`, each meeting what is already reached, on which `A` is a nonzero
constant multiple of the identity off what is already reached. -/
inductive VChain (L : ℝ) (A : AnisoMatR 3) (V : Set R3) : Set R3 → Prop
  | base : VChain L A V (outerSet L)
  | step {Z O : Set R3} (c : ℝ) (hZ : VChain L A V Z) (hO : IsOpen O)
      (hOc : IsPreconnected O) (hOV : ∀ᵐ x ∂(μBox3 L), x ∈ O → x ∈ V) (hOZ : (O ∩ Z).Nonempty)
      (hc : c ≠ 0)
      (hA : ∀ᵐ x ∂(μBox3 L), x ∈ O → x ∉ Z → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
      VChain L A V (Z ∪ O)

/-- **Runge orthogonality through a chain.** As `RungeOuterSupport3D.runge_orthogonal`, with
`A = 1` on `V` replaced by a chain covering `V`. -/
theorem runge_orthogonal_vchain {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) {Z : Set R3} (hZ : VChain L A V Z)
    (hcov : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∈ Z) {F : H1Ambient L}
    (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {v : H1Box3 L} (hvt : HasC2Trace hL v) (hv : IsHarmonicOffOuter hL A V v) :
    ⟪F, v.1⟫ = 0 := by
  obtain ⟨w, hw, hwF⟩ := exists_h10_weak_solution hL hc_min hE F
  obtain ⟨φ, hφ, hvφ⟩ := hvt
  -- Tests supported in the outer region see no source.
  have hB : ∀ O : Set R3, (∀ᵐ x ∂(μBox3 L), x ∈ O → x ∈ V) → ∀ (ψ : R3 → ℝ)
      (hψ : ContDiff ℝ 2 ψ), tsupport ψ ⊆ O →
        h1AnisoBilin L A w (embH1 L hL ψ (hψ.of_le (by norm_num))) = 0 := by
    intro O hOV ψ hψ hsupp
    rw [neumann_identity hL hc_min hE hF hw hwF ψ hψ]
    have hFO : ∀ᵐ x ∂(μBox3 L), x ∈ O → F x = 0 := by
      filter_upwards [hOV, hFV] with x h1 h2 hxO
      exact h2 (h1 hxO)
    exact inner_embH1_eq_zero_of_vanish hL hFO _ hsupp
  -- Along the chain the zero extension of `w` vanishes.
  have hreach : ∀ {Z : Set R3}, VChain L A V Z →
      IsOpen Z ∧ ∀ᵐ x ∂(volume.restrict Z), zext w x = 0 := by
    intro Z hZ
    induction hZ with
    | base => exact ⟨isOpen_outerSet L, zext_ae_zero_outer w⟩
    | step c _ hO hOc hOV hOZ hc hA ih =>
      refine ⟨ih.1.union hO, (ae_restrict_union_iff _ _ _).2 ⟨ih.2, ?_⟩⟩
      exact ae_zext_zero_spread hL hc hw ih.1 hO hOc hOZ ih.2 hA (hB _ hOV)
  obtain ⟨hZo, hZ0⟩ := hreach hZ
  have hZ0' := (ae_restrict_iff' hZo.measurableSet).1 hZ0
  have hval : ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hcov, ae_restrict_of_ae hZ0', ae_restrict_mem (measurableSet_boxSetND b3 L)]
      with x hcx hzx hbx hxV
    rw [← zext_of_mem w hbx]
    exact hzx (hcx hxV)
  have hjet := jet_ae_zero_of_val_ae_zero hL w hV hval
  rw [← neumann_identity_of_trace hL hc_min hE hF hw hwF φ hφ hvφ,
    h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
  exact hv w hw hjet

/-- **Runge density through a chain.** Every `v` with a `C²` trace that is `A`-harmonic away from
the outer region `V` is, on `Q_L \ V`, an `H¹` limit of lifts of `C²` boundary data, when a chain
covers `V`. -/
theorem runge_density_vchain {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) {Z : Set R3} (hZ : VChain L A V Z) (hcov : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∈ Z)
    {v : H1Box3 L} (hvt : HasC2Trace hL v) (hv : IsHarmonicOffOuter hL A V v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), ∫ x in boxSetND b3 L \ V,
      ‖((weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 x -
        v.1 x : E4)‖ ^ 2 < ε := by
  set S := liftRange hL hc_min hE V
  have hperp : restrictOff L V v.1 ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro G hG
    have hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), ⟪zeroExtendOff hV.measurableSet G,
        (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ =
          0 := by
      intro g hg
      rw [inner_zeroExtendOff, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    have := runge_orthogonal_vchain hL hc_min hE hV hZ hcov
      (zeroExtendOff_ae_zero hV.measurableSet G) hF hvt hv
    rwa [inner_zeroExtendOff] at this
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hperp
  have hcl : restrictOff L V v.1 ∈ closure (S : Set (OffOuterL2 L V)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨g, hg, rfl⟩ := exists_of_mem_liftRange hL hc_min hE hbS
  refine ⟨g, hg, ?_⟩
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

variable {n : ℕ}

/-- Chains for a piecewise-constant field, stated through the partition only. -/
inductive PcVChain (L : ℝ) (lab : R3 → Fin n) (V : Set R3) : Set R3 → Prop
  | base : PcVChain L lab V (outerSet L)
  | step {Z O : Set R3} (j : Fin n) (hZ : PcVChain L lab V Z) (hO : IsOpen O)
      (hOc : IsPreconnected O) (hOV : ∀ᵐ x ∂(μBox3 L), x ∈ O → x ∈ V) (hOZ : (O ∩ Z).Nonempty)
      (hlab : ∀ᵐ x ∂(μBox3 L), x ∈ O → x ∉ Z → lab x = j) :
      PcVChain L lab V (Z ∪ O)

theorem PcVChain.vchain {L : ℝ} {lab : R3 → Fin n} {V Z : Set R3} (hZ : PcVChain L lab V Z)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) : VChain L (pcField lab σ) V Z := by
  induction hZ with
  | base => exact VChain.base
  | step j _ hO hOc hOV hOZ hlab ih =>
    exact VChain.step (σ j) ih hO hOc hOV hOZ (hσ j)
      (hlab.mono fun x hx hxO hxZ => by simp [pcField, isoMat3, hx hxO hxZ])

end VChain

/-! ## Section 2: The target potential for a constant piece, energies of pieces -/

section Target

/-- **The target potential is harmonic off the outer region, for a constant piece.** If
`A = c · I` on `B̄(x₀, 3r) ⊆ Q_L°` and the outer region `V` contains the annulus
`r < |x - x₀| < 4r`, then `targetPot x₀ r t` is `A`-harmonic off `V`. -/
theorem isHarmonicOffOuter_targetPot_const {L : ℝ} (hL : 0 < L) {A : AnisoMatR 3} {V : Set R3}
    {x₀ : R3} {r c : ℝ} (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ openBox3 L)
    (hA : ∀ᵐ x ∂(μBox3 L), x ∈ closedBall x₀ (3 * r) →
      A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hshell : ball x₀ (4 * r) \ closedBall x₀ r ⊆ V) (t : ℝ) :
    IsHarmonicOffOuter hL A V
      (embH1 L hL (targetPot x₀ hr t) ((contDiff_targetPot x₀ hr t).of_le (by norm_num))) := by
  intro e he hjet
  have h1 := isHarmonicOffOuter_targetPot hL (O := ball x₀ (4 * r)) hr
    (fun x hx => ⟨mem_ball.2 ((mem_closedBall.1 hx).trans_lt (by linarith)), hball hx⟩) t e he
    (hjet.mono fun x hx hxV => hx (hshell hxV))
  set φ := targetPot x₀ hr t
  have hφ1 : ContDiff ℝ 1 φ := (contDiff_targetPot x₀ hr t).of_le (by norm_num)
  have hscale : h1AnisoBilin L A (embH1 L hL φ hφ1) e =
      c * h1AnisoBilin L (isoMat3 fun _ => 1) (embH1 L hL φ hφ1) e := by
    unfold h1AnisoBilin
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hA, embH1_coeFn hL hφ1] with x hAx hex
    by_cases hx : x ∈ closedBall x₀ (3 * r)
    · rw [hAx hx, isoMat3_one_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]
    · have hns : x ∉ tsupport φ := fun h => hx (tsupport_targetPot_subset x₀ hr t h)
      have h0 : (fun i : Fin 3 => ((embH1 L hL φ hφ1).1 x : E4) i.succ) = 0 := by
        funext i
        rw [hex, jet4_succ_apply]
        unfold gradVec
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hns]; rfl
      simp [h0]
  rw [hscale, h1, mul_zero]

/-- Energies with a.e. ordered weights in `[-1, 1]` are ordered. -/
theorem integral_weight_gradDot_mono {L : ℝ} (hL : 0 < L) {w₁ w₂ : R3 → ℝ}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (h1 : ∀ x, |w₁ x| ≤ 1) (h2 : ∀ x, |w₂ x| ≤ 1)
    (hle : ∀ᵐ x ∂(μBox3 L), w₁ x ≤ w₂ x) (u : H1Box3 L) :
    ∫ x, w₁ x * gradDot u u x ∂(μBox3 L) ≤ ∫ x, w₂ x * gradDot u u x ∂(μBox3 L) :=
  integral_mono_ae
    (integrable_weight_gradDot hL hw₁.aestronglyMeasurable (Eventually.of_forall h1) u u)
    (integrable_weight_gradDot hL hw₂.aestronglyMeasurable (Eventually.of_forall h2) u u)
    (hle.mono fun x hx => mul_le_mul_of_nonneg_right hx (gradDot_self_nonneg u x))

lemma abs_indWeight_le (S : Set R3) (x : R3) : |indWeight S x| ≤ 1 := by
  rw [abs_of_nonneg (indWeight_nonneg S x)]; exact indWeight_le_one S x

variable {n : ℕ}

lemma measurable_pieceInd {lab : R3 → Fin n} (hlab : Measurable lab) (j : Fin n) :
    Measurable (pieceInd lab j) := by
  have : pieceInd lab j = fun x => (fun k : Fin n => if k = j then (1 : ℝ) else 0) (lab x) := rfl
  rw [this]; exact measurable_comp_label hlab (fun k : Fin n => if k = j then (1 : ℝ) else 0)

lemma abs_pieceInd_le (lab : R3 → Fin n) (j : Fin n) (x : R3) : |pieceInd lab j x| ≤ 1 := by
  unfold pieceInd; split_ifs <;> norm_num

theorem pieceEnergy_eq_integral (L : ℝ) (lab : R3 → Fin n) (j : Fin n) (u : H1Box3 L) :
    pieceEnergy L lab j u = ∫ x, pieceInd lab j x * gradDot u u x ∂(μBox3 L) :=
  h1AnisoBilin_isoMat3 L _ u u

theorem pieceEnergy_nonneg' (L : ℝ) (lab : R3 → Fin n) (j : Fin n) (u : H1Box3 L) :
    0 ≤ pieceEnergy L lab j u := by
  rw [pieceEnergy_eq_integral]
  refine integral_nonneg fun x => mul_nonneg ?_ (gradDot_self_nonneg u x)
  unfold pieceInd; split_ifs <;> norm_num

/-- `μ(B(x₀, r)) > 0` for a ball inside the open cube. -/
theorem measureReal_ball_pos {L : ℝ} {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ openBox3 L) : 0 < (μBox3 L).real (ball x₀ r) := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_ball,
    Set.inter_eq_left.2 (hball.trans (openBox3_subset L))]
  exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

end Target

/-! ## Section 3: Localizing regions give Harrach definiteness -/

section Localizing

variable {n : ℕ}

/-- **A localizing region for piece `j` against the labels `K`.** A ball `B̄(x₀, 3r)` of the open
cube inside piece `j`, and an open outer region `V` that misses `B̄(x₀, r)`, contains the annulus
`r < |x - x₀| < 4r`, meets no piece of `K` other than `j`, and is covered by a chain. -/
structure IsLocalizing (L : ℝ) (lab : R3 → Fin n) (K : Set (Fin n)) (j : Fin n) (x₀ : R3)
    (r : ℝ) (V : Set R3) : Prop where
  pos : 0 < r
  ball_sub : closedBall x₀ (3 * r) ⊆ openBox3 L
  lab_ball : ∀ᵐ x ∂(μBox3 L), x ∈ closedBall x₀ (3 * r) → lab x = j
  isOpen : IsOpen V
  disj : Disjoint V (closedBall x₀ r)
  shell : ball x₀ (4 * r) \ closedBall x₀ r ⊆ V
  avoid : ∀ᵐ x ∂(μBox3 L), x ∈ V → lab x ∈ K → lab x = j
  chain : ∃ Z, PcVChain L lab V Z ∧ ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∈ Z

/-- Piece `j` has a localizing region against `K`. -/
def HasLocalizingRegion (L : ℝ) (lab : R3 → Fin n) (K : Set (Fin n)) (j : Fin n) : Prop :=
  ∃ x₀ r V, IsLocalizing L lab K j x₀ r V

/-- **Localized potentials for a piecewise-constant background.** If `κⱼ > 0` and piece `j` has a
localizing region against the support of `κ`, every value vector `σ` has a probe with positive
sandwich form: the energy of the lift in piece `j` is large, in the other changed pieces small. -/
theorem exists_pos_pcLinForm_of_localizing {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {κ : Fin n → ℝ} {j : Fin n} (hj : 0 < κ j)
    {x₀ : R3} {r : ℝ} {V : Set R3} (hloc : IsLocalizing L lab {i | κ i ≠ 0} j x₀ r V)
    (σ : Fin n → ℝ) : ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g := by
  obtain ⟨Z, hZ, hcov⟩ := hloc.chain
  have hr := hloc.pos
  have hVm : MeasurableSet V := hloc.isOpen.measurableSet
  have hE := isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hab σ)
  have hσ0 : ∀ i, clampVec a b σ i ≠ 0 := fun i => (ha.trans_le (clampVec_mem hab σ i).1).ne'
  set m := (μBox3 L).real (ball x₀ r) with hmdef
  have hm : 0 < m := measureReal_ball_pos hr fun x hx =>
    hloc.ball_sub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
  set S : ℝ := ∑ i, |κ i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  set t : ℝ := Real.sqrt ((4 * S / κ j + 4) / m) with htdef
  have ht2 : t ^ 2 * m = 4 * S / κ j + 4 := by
    rw [htdef, Real.sq_sqrt (by positivity)]; field_simp
  set v := embH1 L hL (targetPot x₀ hr t) ((contDiff_targetPot x₀ hr t).of_le (by norm_num))
  have hvh : IsHarmonicOffOuter hL (pcField lab (clampVec a b σ)) V v :=
    isHarmonicOffOuter_targetPot_const hL hr hloc.ball_sub (c := clampVec a b σ j)
      (hloc.lab_ball.mono fun x hx hxb => by simp [pcField, isoMat3, hx hxb]) hloc.shell t
  obtain ⟨g, hg, hgε⟩ := runge_density_vchain hL ha hE hloc.isOpen (hZ.vchain hσ0) hcov
    ⟨targetPot x₀ hr t, (contDiff_targetPot x₀ hr t).of_le (by norm_num),
      by rw [sub_self]; exact (H10Box3 L hL).zero_mem⟩ hvh one_pos
  refine ⟨⟨g, hg⟩, ?_⟩
  set u := pcLift hL ha hab hlab σ (c2H1 L hL ⟨g, hg⟩)
  have hu : u = weakAnisoDirichletLiftMeas hL ha hE (embH1 L hL g (hg.of_le (by norm_num))) :=
    rfl
  rw [← hu] at hgε
  -- the energy of `u` in piece `j` is large
  have hballV : ball x₀ r ⊆ Vᶜ := fun x hx hxV =>
    Set.disjoint_left.1 hloc.disj hxV (ball_subset_closedBall hx)
  have hlow := regionEnergy_le_two_mul_add hL measurableSet_ball hVm hballV v u
  rw [regionEnergy_targetPot_of_subset hL hr t measurableSet_ball
    (ball_subset_ball (by linarith)), ← hmdef] at hlow
  have hsymm : ∫ x in boxSetND b3 L \ V, ‖((v.1 x : E4) - u.1 x)‖ ^ 2 =
      ∫ x in boxSetND b3 L \ V, ‖((u.1 x : E4) - v.1 x)‖ ^ 2 := by
    congr 1; funext x; rw [norm_sub_rev]
  rw [hsymm] at hlow
  have hEj : regionEnergy L (ball x₀ r) u ≤ pieceEnergy L lab j u := by
    rw [regionEnergy_eq, pieceEnergy_eq_integral]
    refine integral_weight_gradDot_mono hL (measurable_indWeight measurableSet_ball)
      (measurable_pieceInd hlab j) (abs_indWeight_le _) (abs_pieceInd_le lab j) ?_ u
    filter_upwards [hloc.lab_ball] with x hx
    by_cases hxb : x ∈ ball x₀ r
    · have hl : lab x = j := hx (closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall hxb))
      simp [indWeight, pieceInd, hxb, hl]
    · simp only [indWeight, Set.indicator_of_notMem hxb]
      unfold pieceInd; split_ifs <;> norm_num
  -- the energy of `u` in the other changed pieces is small
  set T : Set R3 := (V ∪ closedBall x₀ (3 * r))ᶜ with hTdef
  have hTm : MeasurableSet T := (hVm.union measurableSet_closedBall).compl
  have hTV : T ⊆ Vᶜ := fun x hx hxV => hx (Or.inl hxV)
  have hup := regionEnergy_le_two_mul_add hL hTm hVm hTV u v
  rw [regionEnergy_targetPot_of_disjoint hL hr t (fun x (hx : x ∈ T) h => hx (Or.inr h))] at hup
  have hT2 : regionEnergy L T u ≤ 2 := by linarith
  have hEi : ∀ i, i ≠ j → κ i ≠ 0 → pieceEnergy L lab i u ≤ 2 := by
    intro i hij hκi
    refine le_trans ?_ hT2
    rw [regionEnergy_eq, pieceEnergy_eq_integral]
    refine integral_weight_gradDot_mono hL (measurable_pieceInd hlab i)
      (measurable_indWeight hTm) (abs_pieceInd_le lab i) (abs_indWeight_le _) ?_ u
    filter_upwards [hloc.lab_ball, hloc.avoid] with x h1 h2
    by_cases hx : lab x = i
    · have hxT : x ∈ T := by
        rintro (hxV | hxB)
        · exact hij (hx ▸ h2 hxV (by simpa [hx] using hκi))
        · exact hij (hx ▸ h1 hxB)
      simp [indWeight, pieceInd, hx, hxT]
    · simp only [pieceInd, hx, ↓reduceIte]
      exact indWeight_nonneg _ _
  -- assemble
  have hrest : -(2 * S) ≤ ∑ i ∈ Finset.univ.erase j, κ i * pieceEnergy L lab i u := by
    have hterm : ∀ i ∈ Finset.univ.erase j, -(2 * |κ i|) ≤ κ i * pieceEnergy L lab i u := by
      intro i hi
      by_cases hκ : κ i = 0
      · simp [hκ]
      · have h0 := pieceEnergy_nonneg' L lab i u
        have h2 := hEi i (Finset.ne_of_mem_erase hi) hκ
        have h3 : -(|κ i| * pieceEnergy L lab i u) ≤ κ i * pieceEnergy L lab i u := by
          have := mul_le_mul_of_nonneg_right (neg_abs_le (κ i)) h0
          linarith
        nlinarith [abs_nonneg (κ i)]
    have hsum := Finset.sum_le_sum hterm
    have hSj : -(2 * S) ≤ ∑ i ∈ Finset.univ.erase j, -(2 * |κ i|) := by
      have := Finset.add_sum_erase Finset.univ (fun i => -(2 * |κ i|)) (Finset.mem_univ j)
      rw [hSdef, Finset.mul_sum, ← Finset.sum_neg_distrib, ← this]
      linarith [abs_nonneg (κ j)]
    linarith
  have hlarge : 4 * S / κ j + 1 ≤ 2 * pieceEnergy L lab j u := by linarith
  have hkey : κ j * (4 * S / κ j + 1) = 4 * S + κ j := by field_simp
  have hjE : 4 * S + κ j ≤ 2 * (κ j * pieceEnergy L lab j u) := by
    have := mul_le_mul_of_nonneg_left hlarge hj.le
    linarith
  unfold pcLinForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  linarith

/-- **Harrach definiteness from localizing regions.** If every nonempty set `K` of labels has a
piece `j ∈ K` with a localizing region against `K`, the partition is definite. -/
theorem harrachDefinite_of_localizing {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab)
    (hloc : ∀ K : Set (Fin n), K.Nonempty → ∃ j ∈ K, HasLocalizingRegion L lab K j) :
    HarrachDefinite hL ha hab hlab := by
  intro κ hκ
  obtain ⟨i, hi⟩ : ∃ i, κ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hκ (funext h)
  obtain ⟨j, hj, x₀, r, V, hl⟩ := hloc {i | κ i ≠ 0} ⟨i, hi⟩
  rcases lt_or_gt_of_ne (show κ j ≠ 0 from hj) with hneg | hpos
  · right
    intro σ _
    have hK : {i | (-κ) i ≠ 0} = {i | κ i ≠ 0} := by ext; simp
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_localizing hL ha hab hlab (κ := -κ)
      (by simpa using hneg) (hK ▸ hl) σ
    exact ⟨g, by rw [pcLinForm_neg] at hg; linarith⟩
  · left
    intro σ _
    exact exists_pos_pcLinForm_of_localizing hL ha hab hlab hpos hl σ

/-- **Lipschitz stability from finitely many measurements, for partitions with localizing
regions.** -/
theorem pc_lipschitz_stability_of_localizing {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab)
    (hloc : ∀ K : Set (Fin n), K.Nonempty → ∃ j ∈ K, HasLocalizingRegion L lab K j) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| :=
  pc_lipschitz_stability_of_definiteOn hL ha hab hlab
    fun κ hκ _ => harrachDefinite_of_localizing hL ha hab hlab hloc κ hκ

end Localizing

/-! ## Section 4: Inclusions -/

section Inclusion

lemma inner_b3_apply (k : Fin 3) (x : R3) : ⟪b3 k, x⟫ = x k := by
  simp [b3, EuclideanSpace.inner_single_left]

theorem mem_openBox3_iff {L : ℝ} {x : R3} : x ∈ openBox3 L ↔ ∀ k : Fin 3, |x k| < L / 2 := by
  unfold openBox3
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, inner_b3_apply, abs_lt]
  refine forall_congr' fun k => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

lemma abs_apply_le_norm (x : R3) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k

/-- The open cube lies in `B(0, 2L)`. -/
theorem openBox3_subset_ball {L : ℝ} (hL : 0 < L) : openBox3 L ⊆ ball 0 (2 * L) := by
  intro x hx
  rw [mem_openBox3_iff] at hx
  have hsq : ‖x‖ ^ 2 < (2 * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h : ∀ k : Fin 3, ‖x k‖ ^ 2 < (L / 2) ^ 2 := fun k => by
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_lt_sq' (by linarith [neg_abs_le (x k), hx k]) ((le_abs_self _).trans_lt (hx k))
    nlinarith [h 0, h 1, h 2]
  rw [mem_ball, dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- A point of the exterior of the cube in `B(0, 2L)`, outside every subset of the open cube. -/
theorem le0_mem {L : ℝ} (hL : 0 < L) :
    L • e0 ∈ ball (0 : R3) (2 * L) ∧ L • e0 ∈ outerSet L ∧ L • e0 ∉ openBox3 L := by
  have h0 : (L • e0) 0 = L := by simp [e0]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
      abs_of_pos hL]
    linarith
  · exact Set.mem_iUnion.2 ⟨0, by rw [Set.mem_ofPred_eq, h0, abs_of_pos hL]; linarith⟩
  · intro h
    have := (mem_openBox3_iff.1 h 0)
    rw [h0, abs_of_pos hL] at this
    linarith

open Classical in
/-- Two pieces: the inclusion `D` (label `0`) and the rest (label `1`). -/
noncomputable def inclLabel (D : Set R3) (x : R3) : Fin 2 := if x ∈ D then 0 else 1

theorem measurable_inclLabel {D : Set R3} (hD : IsClosed D) : Measurable (inclLabel D) := by
  classical
  exact Measurable.ite hD.measurableSet measurable_const measurable_const

theorem inclLabel_of_mem {D : Set R3} {x : R3} (hx : x ∈ D) : inclLabel D x = 0 := by
  classical
  simp [inclLabel, hx]

theorem inclLabel_of_notMem {D : Set R3} {x : R3} (hx : x ∉ D) : inclLabel D x = 1 := by
  classical
  simp [inclLabel, hx]

/-- The rest has a localizing region, near a ball of the cube outside `D`. -/
theorem hasLocalizingRegion_rest {L : ℝ} (hL : 0 < L) {D : Set R3} (hD : IsClosed D)
    (hDQ : D ⊆ openBox3 L) (hconn : IsPreconnected (ball 0 (2 * L) \ D)) {y₀ : R3} {s : ℝ}
    (hs : 0 < s) (hout : closedBall y₀ (4 * s) ⊆ openBox3 L \ D) (K : Set (Fin 2)) :
    HasLocalizingRegion L (inclLabel D) K 1 := by
  have hb4 : ball y₀ (4 * s) ⊆ ball 0 (2 * L) \ D := fun x hx =>
    ⟨openBox3_subset_ball hL (hout (ball_subset_closedBall hx)).1,
      (hout (ball_subset_closedBall hx)).2⟩
  set V := (ball 0 (2 * L) \ D) \ closedBall y₀ s with hVdef
  obtain ⟨hp2, hpo, hpQ⟩ := le0_mem hL
  have hpV : L • e0 ∈ V := ⟨⟨hp2, fun h => hpQ (hDQ h)⟩, fun h =>
    hpQ (hout (closedBall_subset_closedBall (by linarith) h)).1⟩
  have hVo : IsOpen V := (isOpen_ball.sdiff hD).sdiff isClosed_closedBall
  refine ⟨y₀, s, V, hs, fun x hx => (hout (closedBall_subset_closedBall (by linarith) hx)).1,
    Eventually.of_forall fun x hx =>
      inclLabel_of_notMem (hout (closedBall_subset_closedBall (by linarith) hx)).2,
    hVo, Set.disjoint_left.2 fun x hx => hx.2, fun x hx => ⟨hb4 hx.1, hx.2⟩,
    Eventually.of_forall fun x hx _ => inclLabel_of_notMem hx.1.2, ?_⟩
  refine ⟨outerSet L ∪ V, PcVChain.step 1 PcVChain.base hVo
    (isPreconnected_diff_closedBall (isOpen_ball.sdiff hD) hconn hs.le (by linarith) hb4)
    (Eventually.of_forall fun x hx => hx) ⟨L • e0, hpV, hpo⟩
    (Eventually.of_forall fun x hx _ => inclLabel_of_notMem hx.1.2),
    Eventually.of_forall fun x hx => Or.inr hx⟩

/-- The inclusion has a localizing region against any `K` without the rest. -/
theorem hasLocalizingRegion_incl {L : ℝ} (hL : 0 < L) {D : Set R3} (hD : IsClosed D)
    (hDQ : D ⊆ openBox3 L) (hconn : IsPreconnected (ball 0 (2 * L) \ D)) {c : R3} {ρ : ℝ}
    (hρ : 0 < ρ) (hin : closedBall c (4 * ρ) ⊆ D) {K : Set (Fin 2)} (hK : (1 : Fin 2) ∉ K) :
    HasLocalizingRegion L (inclLabel D) K 0 := by
  have h3 : closedBall c (3 * ρ) ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hin
  have h1 : closedBall c ρ ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hin
  have hb4 : ball c (4 * ρ) ⊆ ball 0 (2 * L) := fun x hx =>
    openBox3_subset_ball hL (hDQ (hin (ball_subset_closedBall hx)))
  set V := ball (0 : R3) (2 * L) \ closedBall c ρ with hVdef
  set O₁ := ball (0 : R3) (2 * L) \ D with hO₁
  obtain ⟨hp2, hpo, hpQ⟩ := le0_mem hL
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hpV : L • e0 ∈ V := ⟨hp2, fun h => hpQ (hDQ (h1 h))⟩
  have hO₁V : O₁ ⊆ V := fun x hx => ⟨hx.1, fun h => hx.2 (h1 h)⟩
  have hstep1 : PcVChain L (inclLabel D) V (outerSet L ∪ O₁) :=
    PcVChain.step 1 PcVChain.base (isOpen_ball.sdiff hD) hconn
      (Eventually.of_forall fun x hx => hO₁V hx) ⟨L • e0, ⟨hp2, fun h => hpQ (hDQ h)⟩, hpo⟩
      (Eventually.of_forall fun x hx _ => inclLabel_of_notMem hx.2)
  have hstep2 : PcVChain L (inclLabel D) V ((outerSet L ∪ O₁) ∪ V) :=
    PcVChain.step 0 hstep1 hVo
      (isPreconnected_diff_closedBall isOpen_ball (convex_ball _ _).isPreconnected hρ.le
        (by linarith) hb4)
      (Eventually.of_forall fun x hx => hx) ⟨L • e0, hpV, Or.inl hpo⟩
      (Eventually.of_forall fun x hx hxZ => by
        by_contra hne
        exact hxZ (Or.inr ⟨hx.1, fun hxD => hne (inclLabel_of_mem hxD)⟩))
  refine ⟨c, ρ, V, hρ, fun x hx => hDQ (h3 hx),
    Eventually.of_forall fun x hx => inclLabel_of_mem (h3 hx), hVo,
    Set.disjoint_left.2 fun x hx => hx.2, fun x hx => ⟨hb4 hx.1, hx.2⟩,
    Eventually.of_forall fun x _ hxK => ?_, _, hstep2, Eventually.of_forall fun x hx => Or.inr hx⟩
  by_contra hne
  have h1' : inclLabel D x = 1 := by
    rcases Fin.exists_fin_two.mp ⟨inclLabel D x, rfl⟩ with h | h
    · exact absurd h hne
    · exact h
  exact hK (h1' ▸ hxK)

/-- **Lipschitz stability for an inclusion (3D, `H¹`).** Let `D` be a closed subset of the open
cube containing a ball `B̄(c, 4ρ)`, with `B(0, 2L) \ D` preconnected, and let a ball `B̄(y₀, 4s)` of
the open cube miss `D`. For the two-piece conductivity `σ₀` on `D`, `σ₁` off `D`, finitely many
boundary measurements determine `(σ₀, σ₁) ∈ [a, b]²` Lipschitz-stably. -/
theorem pc_lipschitz_stability_inclusion_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {D : Set R3} (hD : IsClosed D) (hDQ : D ⊆ openBox3 L)
    (hconn : IsPreconnected (ball 0 (2 * L) \ D)) {c : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (hin : closedBall c (4 * ρ) ⊆ D) {y₀ : R3} {s : ℝ} (hs : 0 < s)
    (hout : closedBall y₀ (4 * s) ⊆ openBox3 L \ D) :
    ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      C * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_inclLabel hD) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_inclLabel hD) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  refine pc_lipschitz_stability_of_localizing hL ha hab (measurable_inclLabel hD) fun K hK => ?_
  by_cases h1 : (1 : Fin 2) ∈ K
  · exact ⟨1, h1, hasLocalizingRegion_rest hL hD hDQ hconn hs hout K⟩
  · obtain ⟨k, hk⟩ := hK
    have h0 : (0 : Fin 2) ∈ K := by
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with h | h
      · exact h ▸ hk
      · exact absurd (h ▸ hk) h1
    exact ⟨0, h0, hasLocalizingRegion_incl hL hD hDQ hconn hρ hin h1⟩

end Inclusion

/-! ## Section 5: Witness: a ball inclusion -/

section BallWitness

/-- **Lipschitz stability for a ball inclusion (3D, `H¹`), no hypotheses.** The conductivity is
`σ₀` on the closed ball `B̄(0, L/4)` and `σ₁` on the rest of `Q_L`. -/
theorem ballInclusion_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      C * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclLabel (isClosed_closedBall (x := (0 : R3)) (ε := L / 4))) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclLabel (isClosed_closedBall (x := (0 : R3)) (ε := L / 4))) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hDQ : closedBall (0 : R3) (L / 4) ⊆ openBox3 L := fun x hx => by
    rw [mem_openBox3_iff]
    intro k
    have := (abs_apply_le_norm x k).trans (by simpa using hx)
    linarith
  have hconn : IsPreconnected (ball (0 : R3) (2 * L) \ closedBall 0 (L / 4)) :=
    isPreconnected_shell_at 0 (by positivity)
  set y₀ : R3 := (3 * L / 8) • e0 with hy₀
  have hny₀ : ‖y₀‖ = 3 * L / 8 := by
    rw [hy₀, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hy₀k : ∀ k : Fin 3, |y₀ k| ≤ 3 * L / 8 := fun k =>
    (abs_apply_le_norm y₀ k).trans hny₀.le
  have hout : closedBall y₀ (4 * (L / 40)) ⊆ openBox3 L \ closedBall 0 (L / 4) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    refine ⟨mem_openBox3_iff.2 fun k => ?_, fun h => ?_⟩
    · have h1 := abs_apply_le_norm (x - y₀) k
      have h2 : |x k| ≤ |(x - y₀) k| + |y₀ k| := by
        have : x k = (x - y₀) k + y₀ k := by simp
        rw [this]; exact abs_add_le _ _
      linarith [hy₀k k]
    · rw [mem_closedBall, dist_zero_right] at h
      have : ‖y₀‖ ≤ ‖x‖ + ‖x - y₀‖ := by
        have := norm_sub_le x (x - y₀)
        rwa [sub_sub_cancel] at this
      linarith
  exact pc_lipschitz_stability_inclusion_3D_H1 hL ha hab isClosed_closedBall hDQ hconn
    (c := 0) (ρ := L / 16) (by positivity) (by rw [show 4 * (L / 16) = L / 4 by ring])
    (by positivity : 0 < L / 40) hout

end BallWitness

/-! ## Section 6: Convex inclusions, a rotated cube -/

section Convex

/-- **The exterior of a bounded convex set in a ball is connected.** For `D ⊆ B̄(0, ρ)` convex and
`ρ < R`, the set `B(0, R) \ D` is preconnected: every point outside `D` runs along the ray from a
point of `D` out to the shell `ρ < |x| < R`, which is connected. -/
theorem isPreconnected_ball_diff_convex {D : Set R3} (hDc : Convex ℝ D) {ρ R : ℝ}
    (hρ : 0 ≤ ρ) (hρR : ρ < R) (hDρ : D ⊆ closedBall 0 ρ) :
    IsPreconnected (ball (0 : R3) R \ D) := by
  set m := (ρ + R) / 2 with hm
  set A := ball (0 : R3) R \ closedBall 0 ρ with hA
  have hAc : IsPreconnected A := isPreconnected_shell_at 0 hρ
  have hAs : A ⊆ ball 0 R \ D := fun x hx => ⟨hx.1, fun h => hx.2 (hDρ h)⟩
  have hpA : m • e0 ∈ A := by
    have hn : ‖m • e0‖ = m := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hn]; linarith
    · rw [mem_closedBall, dist_zero_right, hn]; linarith
  refine isPreconnected_of_forall (m • e0) fun y hy => ?_
  by_cases hyρ : y ∈ closedBall (0 : R3) ρ
  swap
  · exact ⟨A, hAs, hpA, ⟨hy.1, hyρ⟩, hAc⟩
  -- `y` is inside the small ball: run along the ray from a point `c ∈ D` through `y`.
  rcases D.eq_empty_or_nonempty with hD | ⟨c, hc⟩
  · exact ⟨ball 0 R, fun x hx => ⟨hx, by simp [hD]⟩, hAs hpA |>.1, hy.1,
      (convex_ball _ _).isPreconnected⟩
  have hyc : y - c ≠ 0 := sub_ne_zero.2 fun h => hy.2 (h ▸ hc)
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 hyc
  set f : ℝ → R3 := fun s => c + s • (y - c) with hf
  have hfc : Continuous fun s => ‖f s‖ := (continuous_const.add (continuous_id.smul
    continuous_const)).norm
  set S : ℝ := (m + ‖c‖) / ‖y - c‖ + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ (m + ‖c‖) / ‖y - c‖ := div_nonneg (by linarith [norm_nonneg c]) hn.le
    linarith
  have hf1 : f 1 = y := by simp [hf]
  have hyn : ‖y‖ ≤ ρ := by simpa using hyρ
  have hfS : m ≤ ‖f S‖ := by
    have h1 : ‖S • (y - c)‖ ≤ ‖f S‖ + ‖c‖ := by
      have := norm_sub_le (f S) c
      simpa [hf] using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    have h2 : S * ‖y - c‖ = m + ‖c‖ + ‖y - c‖ := by
      rw [hS, add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    linarith
  obtain ⟨s₁, ⟨hs₁1, -⟩, hs₁⟩ := intermediate_value_Icc hS1 hfc.continuousOn
    ⟨by rw [hf1]; linarith, hfS⟩
  have hs₁' : ‖f s₁‖ = m := hs₁
  set y' := f s₁ with hy'
  have hy'A : y' ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; change ‖f s₁‖ < R; rw [hs₁']; linarith
    · rw [mem_closedBall, dist_zero_right, not_le]; change ρ < ‖f s₁‖; rw [hs₁']; linarith
  have hseg : segment ℝ y y' ⊆ ball 0 R \ D := by
    intro z hz
    refine ⟨(convex_ball _ _).segment_subset hy.1 hy'A.1 hz, fun hzD => hy.2 ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    set t := a + b * s₁ with ht
    have ht1 : 1 ≤ t := by nlinarith
    have htpos : 0 < t := by linarith
    have hz' : a • y + b • y' = c + t • (y - c) := by
      rw [hy', hf, ht]
      have : a = 1 - b := by linarith
      subst this
      module
    have hmem := hDc hc hzD (show 0 ≤ 1 - t⁻¹ by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht1) (inv_nonneg.2 htpos.le) (by ring)
    have hyeq : (1 - t⁻¹) • c + t⁻¹ • (a • y + b • y') = y := by
      rw [hz', smul_add, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
      module
    rwa [hyeq] at hmem
  refine ⟨segment ℝ y y' ∪ A, Set.union_subset hseg hAs, Or.inr hpA,
    Or.inl (left_mem_segment ℝ y y'), ?_⟩
  exact IsPreconnected.union y' (right_mem_segment ℝ y y') hy'A
    (convex_segment y y').isPreconnected hAc

/-- **Lipschitz stability for a convex inclusion (3D, `H¹`).** A closed convex `D` inside
`B̄(0, ρ')`, `ρ' < L/2`, containing a ball `B̄(c, 4ρ)`: rotated cubes, ellipsoids, polyhedra. -/
theorem pc_lipschitz_stability_convexInclusion_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {D : Set R3} (hD : IsClosed D) (hDc : Convex ℝ D) {c : R3} {ρ : ℝ}
    (hρ : 0 < ρ) (hin : closedBall c (4 * ρ) ⊆ D) {ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ'L : ρ' < L / 2)
    (hDρ : D ⊆ closedBall 0 ρ') :
    ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      C * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_inclLabel hD) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_inclLabel hD) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hDQ : D ⊆ openBox3 L := fun x hx => by
    rw [mem_openBox3_iff]
    intro k
    have h1 := abs_apply_le_norm x k
    have h2 : ‖x‖ ≤ ρ' := by simpa using hDρ hx
    linarith
  have hconn := isPreconnected_ball_diff_convex hDc hρ' (by linarith : ρ' < 2 * L) hDρ
  set d : ℝ := (ρ' + L / 2) / 2 with hd
  set s : ℝ := (L / 2 - ρ') / 10 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set y₀ : R3 := d • e0 with hy₀
  have hny₀ : ‖y₀‖ = d := by
    rw [hy₀, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by rw [hd]; linarith)]
  have hy₀k : ∀ k : Fin 3, |y₀ k| ≤ d := fun k => (abs_apply_le_norm y₀ k).trans hny₀.le
  have hout : closedBall y₀ (4 * s) ⊆ openBox3 L \ D := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    refine ⟨mem_openBox3_iff.2 fun k => ?_, fun h => ?_⟩
    · have h1 := abs_apply_le_norm (x - y₀) k
      have h2 : |x k| ≤ |(x - y₀) k| + |y₀ k| := by
        have : x k = (x - y₀) k + y₀ k := by simp
        rw [this]; exact abs_add_le _ _
      linarith [hy₀k k]
    · have h1 : ‖x‖ ≤ ρ' := by simpa using hDρ h
      have : ‖y₀‖ ≤ ‖x‖ + ‖x - y₀‖ := by
        have := norm_sub_le x (x - y₀)
        rwa [sub_sub_cancel] at this
      linarith
  exact pc_lipschitz_stability_inclusion_3D_H1 hL ha hab hD hDQ hconn hρ hin hs0 hout

/-- The cube of half-side `h` turned by `45°` about the third axis. -/
def rotCube (h : ℝ) : Set R3 :=
  {x | x 0 + x 1 ∈ Icc (-h) h} ∩ {x | x 0 - x 1 ∈ Icc (-h) h} ∩ {x | x 2 ∈ Icc (-h) h}

theorem mem_rotCube {h : ℝ} {x : R3} :
    x ∈ rotCube h ↔ |x 0 + x 1| ≤ h ∧ |x 0 - x 1| ≤ h ∧ |x 2| ≤ h := by
  simp only [rotCube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, and_assoc]

theorem isClosed_rotCube (h : ℝ) : IsClosed (rotCube h) := by
  have c0 := continuous_coord 0
  have c1 := continuous_coord 1
  exact (((isClosed_Icc.preimage (c0.add c1)).inter (isClosed_Icc.preimage (c0.sub c1))).inter
    (isClosed_Icc.preimage (continuous_coord 2)))

theorem convex_rotCube (h : ℝ) : Convex ℝ (rotCube h) := by
  have l0 := isLinearMap_coord 0
  have l1 := isLinearMap_coord 1
  have hadd : IsLinearMap ℝ fun x : R3 => x 0 + x 1 := IsLinearMap.mk
    (fun x y => by simp only [PiLp.add_apply]; ring)
    (fun r x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  have hsub : IsLinearMap ℝ fun x : R3 => x 0 - x 1 := IsLinearMap.mk
    (fun x y => by simp only [PiLp.add_apply]; ring)
    (fun r x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  exact (((convex_Icc _ _).is_linear_preimage hadd).inter
    ((convex_Icc _ _).is_linear_preimage hsub)).inter
    ((convex_Icc _ _).is_linear_preimage (isLinearMap_coord 2))

/-- **Lipschitz stability for a rotated cube inclusion (3D, `H¹`), no hypotheses.** The
conductivity is `σ₀` on the cube of half-side `L/8` turned by `45°` about the third axis, and `σ₁`
on the rest of `Q_L`. -/
theorem rotCube_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      C * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclLabel (isClosed_rotCube (L / 8))) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclLabel (isClosed_rotCube (L / 8))) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hin : closedBall (0 : R3) (4 * (L / 64)) ⊆ rotCube (L / 8) := by
    intro x hx
    have hn : ‖x‖ ≤ L / 16 := by
      have := mem_closedBall.1 hx; rw [dist_zero_right] at this; linarith
    have h0 := abs_apply_le_norm x 0
    have h1 := abs_apply_le_norm x 1
    have h2 := abs_apply_le_norm x 2
    refine mem_rotCube.2 ⟨?_, ?_, by linarith⟩
    · exact (abs_add_le _ _).trans (by linarith)
    · exact (abs_sub _ _).trans (by linarith)
  have hDρ : rotCube (L / 8) ⊆ closedBall 0 (L / 4) := by
    intro x hx
    obtain ⟨hp, hm, h2⟩ := mem_rotCube.1 hx
    have h0 : |x 0| ≤ L / 8 := by
      rw [abs_le] at hp hm ⊢; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
    have h1 : |x 1| ≤ L / 8 := by
      rw [abs_le] at hp hm ⊢; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
    have hsq : ‖x‖ ^ 2 ≤ (L / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have q : ∀ k : Fin 3, |x k| ≤ L / 8 → ‖x k‖ ^ 2 ≤ (L / 8) ^ 2 := fun k hk => by
        rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq' (by linarith [neg_abs_le (x k)]) ((le_abs_self _).trans hk)
      nlinarith [q 0 h0, q 1 h1, q 2 h2]
    rw [mem_closedBall, dist_zero_right]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact pc_lipschitz_stability_convexInclusion_3D_H1 hL ha hab (isClosed_rotCube _)
    (convex_rotCube _) (by positivity : 0 < L / 64) hin (by positivity) (by linarith) hDρ

end Convex

end MathlibExt.Analysis.Scattering.PiecewiseConstLocalizedPotentials3D
