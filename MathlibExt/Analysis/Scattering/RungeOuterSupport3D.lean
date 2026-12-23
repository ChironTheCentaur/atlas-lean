/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
public import MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation

/-!
# Runge approximation on the 3D cube by duality and unique continuation

Let `A` be a measurable uniformly elliptic symmetric conductivity on the cube `Q_L`, and let `V`
be an open preconnected set that reaches outside the closed cube, with `A = 1` a.e. on `V ∩ Q_L`
(the *outer region*: in inclusion detection, the unbounded component of the complement of the
inclusion, where the background is the identity). Write `u_g` for the weak `A`-harmonic Dirichlet
lift (`weakAnisoDirichletLiftMeas`) of the `C²` boundary datum `g`.

* `runge_orthogonal`: if `F ∈ L²(Q_L; ℝ⁴)` vanishes a.e. on `V` and is orthogonal to the jets
  `(u_g, ∇u_g)` of all lifts of `C²` data, then `F` is orthogonal to the jet of every
  `v ∈ H¹(Q_L)` that is `A`-harmonic against every `e ∈ H¹₀(Q_L)` whose jet vanishes a.e. on `V`.
* `runge_density`: every such `v` is, on `Q_L \ V`, an `H¹` limit of lifts of `C²` data:
  for every `ε > 0` there is a `C²` datum `g` with
  `∫_{Q_L \ V} ‖(u_g, ∇u_g) - (v, ∇v)‖² < ε`.

## Proof

Solve `∫ A ∇w · ∇e = ⟪F, e⟫` for `w ∈ H¹₀(Q_L)` (Lax–Milgram, `exists_h10_weak_solution`). The
orthogonality of `F` to the lifts extends this identity to all `C²` tests, not only those that
vanish on `∂Q_L` (`neumann_identity`). Extended by zero, `w` is then weakly harmonic on `V`
(`A = 1` and `F = 0` there; the integration by parts against a zero-trace function is
`integral_inner_ibpTest_eq_zero`). It vanishes outside the closed cube, so by unique continuation
(`WeakHarmonicUniqueContinuation.ae_eq_zero_of_weaklyHarmonic`) its value, and then its gradient
(`jet_ae_zero_of_val_ae_zero`), vanish a.e. on `V`. Hence `⟪F, v⟫ = ∫ A ∇w · ∇v = 0` by the
assumption on `v`. Density follows from `(Mᗮ)ᗮ = closure M` in `L²(Q_L \ V; ℝ⁴)`.

## Attribution

Runge approximation by duality and unique continuation is classical (Lax 1956; Malgrange 1955);
this is the form used by Gebauer (2008) for localized potentials and by Harrach and Ullrich (2013)
for the monotonicity method. The route and the Lean proof here are our own.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RungeOuterSupport3D

/-- `ℝ⁴`, the jet space `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
local notation "E4" => EuclideanSpace ℝ (Fin 4)

open MeasureTheory Filter Topology Real Matrix Set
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

/-! ## 1. Pointwise jets, partial derivatives, the open cube -/

/-- Pointwise inner product with the integration-by-parts test vector. -/
lemma inner_ibpTestVec (a : E4) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪a, ibpTestVec φ j x⟫ = a 0 * gradVec φ x j + a j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp]
  fin_cases j <;> simp [Fin.succ] <;> ring

/-- Pointwise inner product with a jet. -/
lemma inner_jet4 (a : E4) (φ : R3 → ℝ) (x : R3) :
    ⟪a, jet4 φ x⟫ = a 0 * φ x + ∑ j : Fin 3, a j.succ * gradVec φ x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, jet4,
    WithLp.ofLp_toLp]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  ring

/-- The partial derivative `∂_j φ` as a function. -/
noncomputable def pd (φ : R3 → ℝ) (j : Fin 3) : R3 → ℝ := fun x => gradVec φ x j

lemma gradVec_eq_zero_of_not_mem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    gradVec φ x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  funext i; simp [gradVec, this]

lemma jet4_eq_zero_of_not_mem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    jet4 φ x = 0 := by
  have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hg := gradVec_eq_zero_of_not_mem_tsupport hx
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [jet4, h0]
  · simp [jet4, hg]

/-- `∑_j ∂_j ∂_j φ = Δ φ`. -/
lemma sum_gradVec_pd_eq_laplacian {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    ∑ j : Fin 3, gradVec (pd φ j) x j = Δ φ x := by
  rw [laplacian_eq_sum_secondDeriv hφ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [secondDeriv, gradVec, EuclideanSpace.basisFun_apply]
  rfl

/-- The open cube `{x | ∀ j, ⟪b3 j, x⟫ ∈ (-L/2, L/2)}`. -/
def openBox3 (L : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, ⟪b3 j, x⟫ ∈ Ioo (-L / 2) (L / 2)}

lemma isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have : openBox3 L = ⋂ j : Fin 3, (fun x : R3 => ⟪b3 j, x⟫) ⁻¹' Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBox3]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_const.inner continuous_id)

lemma openBox3_subset (L : ℝ) : openBox3 L ⊆ boxSetND b3 L :=
  fun _ hx j => Ioo_subset_Ioc_self (hx j)

lemma volume_openBox3 {L : ℝ} (hL : 0 < L) : volume (openBox3 L) = ENNReal.ofReal (L ^ 3) := by
  have hpre : boxCoordEquiv b3 ⁻¹' openBox3 L =
      Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-L / 2) (L / 2)) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi, openBox3, Set.mem_ofPred_eq,
      boxCoordEquiv_inner]
  rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage
      (isOpen_openBox3 L).measurableSet.nullMeasurableSet,
    hpre, volume_pi_pi]
  simp only [Real.volume_Ioo, show L / 2 - -L / 2 = L by ring, Fin.prod_univ_three]
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (mul_nonneg hL.le hL.le)]
  congr 1; ring

/-- The faces of the cube are null. -/
lemma volume_box_diff_openBox3 {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b3 L \ openBox3 L) = 0 := by
  rw [measure_sdiff (openBox3_subset L) (isOpen_openBox3 L).measurableSet.nullMeasurableSet
    (by rw [volume_openBox3 hL]; exact ENNReal.ofReal_ne_top),
    volume_boxSetND_b3 hL, volume_openBox3 hL, tsub_self]

lemma ae_μBox3_mem_openBox3 {L : ℝ} (hL : 0 < L) : ∀ᵐ x ∂(μBox3 L), x ∈ openBox3 L := by
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  have h0 := volume_box_diff_openBox3 hL
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro x hx
  simp only [Classical.not_imp, Set.mem_ofPred_eq] at hx
  exact ⟨hx.1, hx.2⟩

/-- A function with `tsupport` in the open cube vanishes on `∂Q_L`. -/
lemma vanishesBoxBdryR_of_tsupport {L : ℝ} {ψ : R3 → ℝ} (h : tsupport ψ ⊆ openBox3 L) :
    VanishesBoxBdryR L ψ := by
  intro j y _
  have hnot : ∀ t, (t = L / 2 ∨ t = -L / 2) → ψ (boxPoint b3 j t y) = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have hj := h hmem j
      rw [boxPoint_inner_same] at hj
      rcases ht with rfl | rfl
      · exact lt_irrefl _ hj.2
      · exact lt_irrefl _ hj.1
  exact ⟨hnot _ (Or.inl rfl), hnot _ (Or.inr rfl)⟩

/-- Each coordinate of an `L²(Q_L; ℝ⁴)` field is in `L²(Q_L)`. -/
lemma memLp_coord {L : ℝ} (U : H1Ambient L) (k : Fin 4) :
    MemLp (fun x => (U x : E4) k) 2 (μBox3 L) := by
  have hm := Lp.memLp U
  refine hm.of_le ?_ (Eventually.of_forall fun x => ?_)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
      hm.aestronglyMeasurable
  · exact PiLp.norm_apply_le (U x) k

lemma integrable_coord_mul {L : ℝ} (U : H1Ambient L) (k : Fin 4) {f : R3 → ℝ}
    (hf : Continuous f) : Integrable (fun x => (U x : E4) k * f x) (μBox3 L) :=
  (memLp_coord U k).integrable_mul (memLp_two_μBox3_of_continuous L hf)

/-! ## 2. Integration by parts against `H¹₀(Q_L)` -/

/-- For `e ∈ C²` vanishing on `∂Q_L` and `ψ ∈ C¹`: `∫ (e ∂_j ψ + ∂_j e ψ) = 0`, read off from
`embH1 ψ ∈ H¹(Q_L)` tested against `e`. -/
lemma inner_embH1_ibpTestLp_eq_zero {L : ℝ} (hL : 0 < L) {e ψ : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) (hψ : ContDiff ℝ 1 ψ) (j : Fin 3) :
    ⟪(embH1 L hL e (he.of_le (by norm_num))).1, ibpTestLp L ψ hψ j⟫ = 0 := by
  have hmem := (embH1 L hL ψ hψ).2 e he hb j
  rw [MeasureTheory.L2.inner_def] at hmem ⊢
  refine (integral_congr_ae ?_).trans hmem
  dsimp only [embH1, ibpTestLp]
  filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (he.of_le (by norm_num)))).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hψ)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hψ j)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (he.of_le (by norm_num)) j)).coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, inner_ibpTestVec, inner_ibpTestVec]
  simp only [jet4, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
  ring

/-- The integration-by-parts identity extends from `C²` zero-trace functions to `H¹₀(Q_L)`. -/
theorem inner_ibpTestLp_eq_zero_of_mem_H10 {L : ℝ} (hL : 0 < L) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (j : Fin 3) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) :
    ⟪w.1, ibpTestLp L ψ hψ j⟫ = 0 := by
  refine H10Box3_closed_prop hL (P := fun u => ⟪u.1, ibpTestLp L ψ hψ j⟫ = 0) ?_ ?_ w hw
  · exact isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
  · intro e he hb
    exact inner_embH1_ibpTestLp_eq_zero hL he hb hψ j

lemma contDiff_pd {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (j : Fin 3) : ContDiff ℝ 1 (pd φ j) := by
  unfold pd gradVec
  exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_laplacian {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  have : Δ φ = fun x => ∑ j : Fin 3, gradVec (pd φ j) x j :=
    funext fun x => (sum_gradVec_pd_eq_laplacian hφ x).symm
  rw [this]
  exact continuous_finsetSum _ fun j _ => continuous_gradVec_coord_h1 (contDiff_pd hφ j) j

/-- **Integration by parts against `H¹₀(Q_L)`:** for `w ∈ H¹₀(Q_L)` and `φ ∈ C²(ℝ³)` (no
boundary condition on `φ`), `∫_{Q_L} w Δφ + ∇w · ∇φ = 0`. -/
theorem integral_val_laplacian_add_grad_eq_zero {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) :
    ∫ x, ((w.1 x : E4) 0 * Δ φ x +
      ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j) ∂(μBox3 L) = 0 := by
  have h := fun j => inner_ibpTestLp_eq_zero_of_mem_H10 hL (contDiff_pd hφ j) j hw
  have hsum : ∑ j : Fin 3, ⟪w.1, ibpTestLp L (pd φ j) (contDiff_pd hφ j) j⟫ = 0 := by
    simp [h]
  simp_rw [MeasureTheory.L2.inner_def] at hsum
  rw [← integral_finsetSum _ (fun j _ => L2.integrable_inner _ _)] at hsum
  refine (integral_congr_ae ?_).trans hsum
  have hae := fun j : Fin 3 => (memLp_two_μBox3_of_continuous L
    (continuous_ibpTestVec (contDiff_pd hφ j) j)).coeFn_toLp
  filter_upwards [ae_all_iff.mpr hae] with x hx
  dsimp only [ibpTestLp]
  simp_rw [hx, inner_ibpTestVec]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_gradVec_pd_eq_laplacian hφ]
  simp [pd]

/-! ## 3. The Neumann identity -/

/-- If `F` is orthogonal to the jets of all lifts of `C²` data and `w ∈ H¹₀` solves
`∫ A ∇w · ∇e = ⟪F, e⟫` on `H¹₀`, the identity holds for every `C²` test, without a boundary
condition (`w` has zero conormal derivative in the weak sense). -/
theorem neumann_identity {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {F : H1Ambient L}
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) :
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
  rw [hsplit, h1, h2, zero_add, Submodule.coe_sub, inner_sub_right, hF φ hφ, sub_zero]

/-- The Neumann identity for every `v` with a `C²` boundary trace (`v - embH1 φ ∈ H¹₀`). -/
theorem neumann_identity_of_trace {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {F : H1Ambient L}
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫)
    {v : H1Box3 L} (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hv : v - embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL) :
    h1AnisoBilin L A w v = ⟪F, v.1⟫ := by
  set p := embH1 L hL φ (hφ.of_le (by norm_num))
  have hsplit : v = p + (v - p) := by abel
  have e1 : h1AnisoBilin L A w v = h1AnisoBilin L A w p + h1AnisoBilin L A w (v - p) := by
    rw [← h1AnisoBilin_add_right_meas hL hc_min hE, ← hsplit]
  rw [e1, neumann_identity hL hc_min hE hF hw hwF φ hφ, hwF _ hv, ← inner_add_right,
    ← Submodule.coe_add, ← hsplit]

/-! ## 4. Zero extension, weak harmonicity on the outer region, unique continuation -/

/-- The value component of `u ∈ H¹(Q_L)`, extended by zero outside `Q_L`. -/
noncomputable def zeroExtVal {L : ℝ} (u : H1Box3 L) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (u.1 x : E4) 0

lemma memLp_zeroExtVal {L : ℝ} (u : H1Box3 L) : MemLp (zeroExtVal u) 2 volume := by
  unfold zeroExtVal
  rw [memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  exact memLp_coord u.1 0

/-- `A ∇w · ∇φ = ∇w · ∇φ` when `A = 1` on `V ⊇ tsupport φ`. -/
lemma h1AnisoBilin_embH1_eq_of_one {L : ℝ} (hL : 0 < L) {A : AnisoMatR 3} {V : Set R3}
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ V) (w : H1Box3 L) :
    h1AnisoBilin L A w (embH1 L hL φ hφ) =
      ∫ x, ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  dsimp only [embH1]
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp, hAV]
    with x hx hA
  rw [hx]
  by_cases hxV : x ∈ V
  · rw [hA hxV, Matrix.one_mulVec]
    simp [dotProduct, jet4]
  · have hg := gradVec_eq_zero_of_not_mem_tsupport (fun h => hxV (hsupp h))
    simp [jet4, hg, dotProduct, show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl]

/-- `⟪F, jet φ⟫ = 0` when `F = 0` on `V ⊇ tsupport φ`. -/
lemma inner_embH1_eq_zero_of_vanish {L : ℝ} (hL : 0 < L) {V : Set R3} {F : H1Ambient L}
    (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ V) : ⟪F, (embH1 L hL φ hφ).1⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  dsimp only [embH1]
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp, hFV]
    with x hx hF
  rw [hx]
  by_cases hxV : x ∈ V
  · rw [hF hxV, inner_zero_left]; rfl
  · rw [jet4_eq_zero_of_not_mem_tsupport (fun h => hxV (hsupp h)), inner_zero_right]; rfl

/-- **The dual solution is weakly harmonic on the outer region.** -/
theorem isWeaklyHarmonicOnReal_zeroExtVal {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) {F : H1Ambient L}
    (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫) :
    IsWeaklyHarmonicOnReal V (zeroExtVal w) := by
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
  have e3 : ∫ x, ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j
      ∂(μBox3 L) = 0 := by
    rw [← h1AnisoBilin_embH1_eq_of_one hL hAV (hφ2.of_le (by norm_num)) hsupp w,
      neumann_identity hL hc_min hE hF hw hwF φ hφ2]
    exact inner_embH1_eq_zero_of_vanish hL hFV _ hsupp
  rw [e1]; linarith

/-- **Unique continuation for the dual solution:** its value vanishes a.e. on the outer region. -/
theorem val_ae_zero_of_outer {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) {F : H1Ambient L}
    (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hWo : IsOpen (V \ closedBox3 L) := hV.sdiff (isCompact_closedBox3 L).isClosed
  have hzero : ∀ᵐ x ∂(volume.restrict (V \ closedBox3 L)), zeroExtVal w x = 0 := by
    rw [ae_restrict_iff' hWo.measurableSet]
    refine Eventually.of_forall fun x hx => ?_
    have : x ∉ boxSetND b3 L := fun h => hx.2 (boxSetND_subset_closedBox3 L h)
    simp [zeroExtVal, this]
  have h := ae_eq_zero_of_weaklyHarmonic hV hVc (memLp_zeroExtVal w)
    (isWeaklyHarmonicOnReal_zeroExtVal hL hc_min hE hAV hFV hF hw hwF) hWo sdiff_subset hVout
    hzero
  rw [ae_restrict_iff' hV.measurableSet] at h
  have h' : ∀ᵐ x ∂(μBox3 L), x ∈ V → zeroExtVal w x = 0 := ae_restrict_of_ae h
  filter_upwards [h', ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxQ hxV
  have := hx hxV
  simpa [zeroExtVal, hxQ] using this

/-! ## 5. The gradient vanishes where the value does -/

/-- If the value of `U ∈ H¹(Q_L)` vanishes a.e. on an open set `O`, so does its whole jet. -/
theorem jet_ae_zero_of_val_ae_zero {L : ℝ} (hL : 0 < L) (U : H1Box3 L) {O : Set R3}
    (hO : IsOpen O) (h0 : ∀ᵐ x ∂(μBox3 L), x ∈ O → (U.1 x : E4) 0 = 0) :
    ∀ᵐ x ∂(μBox3 L), x ∈ O → U.1 x = 0 := by
  have hO' : IsOpen (O ∩ openBox3 L) := hO.inter (isOpen_openBox3 L)
  have hgrad : ∀ j : Fin 3, ∀ᵐ x ∂volume, x ∈ O ∩ openBox3 L →
      (U.1 x : E4) j.succ = 0 := by
    intro j
    have hint : IntegrableOn (fun x => (U.1 x : E4) j.succ)
        (boxSetND b3 L) volume := (memLp_coord U.1 j.succ).integrable one_le_two
    have hloc := (hint.mono_set
      (inter_subset_right.trans (openBox3_subset L) : O ∩ openBox3 L ⊆ _)).locallyIntegrableOn
    refine hO'.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro ψ hψ _ hψs
    have hψ2 : ContDiff ℝ 2 ψ := contDiff_two_of_top hψ
    have hb := vanishesBoxBdryR_of_tsupport (hψs.trans inter_subset_right)
    have hm := U.2 ψ hψ2 hb j
    rw [MeasureTheory.L2.inner_def] at hm
    have e1 : ∫ x, ψ x • (U.1 x : E4) j.succ =
        ∫ x, ψ x • (U.1 x : E4) j.succ ∂(μBox3 L) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : x ∉ tsupport ψ := fun h => hx (openBox3_subset L (inter_subset_right (hψs h)))
      simp [image_eq_zero_of_notMem_tsupport this]
    rw [e1, ← hm]
    refine integral_congr_ae ?_
    dsimp only [ibpTestLp]
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (hψ2.of_le (by norm_num)) j)).coeFn_toLp, h0] with x hx hx0
    rw [hx, inner_ibpTestVec, smul_eq_mul]
    by_cases hxO : x ∈ O
    · rw [hx0 hxO]; ring
    · have : x ∉ tsupport ψ := fun h => hxO (inter_subset_left (hψs h))
      rw [gradVec_eq_zero_of_not_mem_tsupport this]; simp [mul_comm]
  filter_upwards [h0, ae_μBox3_mem_openBox3 hL, ae_restrict_of_ae (ae_all_iff.mpr hgrad)]
    with x hx0 hxo hg hxO
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simpa using hx0 hxO
  · simpa using hg j ⟨hxO, hxo⟩

/-! ## 6. Runge orthogonality -/

/-- `v ∈ H¹(Q_L)` is weakly `A`-harmonic away from the outer region `V`: against every
`e ∈ H¹₀(Q_L)` whose jet `(e, ∇e)` vanishes a.e. on `V`. -/
def IsHarmonicOffOuter {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (V : Set R3) (v : H1Box3 L) :
    Prop :=
  ∀ e ∈ H10Box3 L hL, (∀ᵐ x ∂(μBox3 L), x ∈ V → e.1 x = 0) → h1AnisoBilin L A v e = 0

/-- `v ∈ H¹(Q_L)` has a `C²` boundary trace: `v - embH1 φ ∈ H¹₀(Q_L)` for some `φ ∈ C²`. -/
def HasC2Trace {L : ℝ} (hL : 0 < L) (v : H1Box3 L) : Prop :=
  ∃ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), v - embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL

/-- **Runge orthogonality.** `F ∈ L²(Q_L; ℝ⁴)` vanishing on the outer region `V` and orthogonal
to the jets of all lifts of `C²` data is orthogonal to the jet of every `v` with a `C²` trace
that is `A`-harmonic away from `V`. -/
theorem runge_orthogonal {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) {F : H1Ambient L}
    (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {v : H1Box3 L} (hvt : HasC2Trace hL v) (hv : IsHarmonicOffOuter hL A V v) :
    ⟪F, v.1⟫ = 0 := by
  obtain ⟨w, hw, hwF⟩ := exists_h10_weak_solution hL hc_min hE F
  obtain ⟨φ, hφ, hvφ⟩ := hvt
  have hval := val_ae_zero_of_outer hL hc_min hE hV hVc hVout hAV hFV hF hw hwF
  have hjet := jet_ae_zero_of_val_ae_zero hL w hV hval
  rw [← neumann_identity_of_trace hL hc_min hE hF hw hwF φ hφ hvφ,
    h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
  exact hv w hw hjet

/-! ## 7. Runge density -/

/-- `L²(Q_L \ V; ℝ⁴)`. -/
noncomputable abbrev OffOuterL2 (L : ℝ) (V : Set R3) :=
  Lp (E4) 2 ((μBox3 L).restrict Vᶜ)

/-- Restriction `L²(Q_L; ℝ⁴) → L²(Q_L \ V; ℝ⁴)`. -/
noncomputable def restrictOff (L : ℝ) (V : Set R3) : H1Ambient L →L[ℝ] OffOuterL2 L V :=
  LpToLpRestrictCLM R3 (E4) ℝ (μBox3 L) 2 Vᶜ

/-- `‖U|_{Q_L \ V}‖² = ∫_{Q_L \ V} ‖U‖²`. -/
theorem norm_restrictOff_sq {L : ℝ} {V : Set R3} (hV : MeasurableSet V) (U : H1Ambient L) :
    ‖restrictOff L V U‖ ^ 2 = ∫ x in boxSetND b3 L \ V, ‖(U x : E4)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hμ : (μBox3 L).restrict Vᶜ = volume.restrict (boxSetND b3 L \ V) := by
    rw [Measure.restrict_restrict hV.compl, Set.sdiff_eq, Set.inter_comm]
  rw [← hμ]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ Vᶜ U] with x hx
  change ⟪(LpToLpRestrictCLM R3 (E4) ℝ (μBox3 L) 2 Vᶜ U) x,
    (LpToLpRestrictCLM R3 (E4) ℝ (μBox3 L) 2 Vᶜ U) x⟫ = _
  rw [hx, real_inner_self_eq_norm_sq]

/-- Extension by zero `L²(Q_L \ V; ℝ⁴) → L²(Q_L; ℝ⁴)`. -/
noncomputable def zeroExtendOff {L : ℝ} {V : Set R3} (hV : MeasurableSet V)
    (G : OffOuterL2 L V) : H1Ambient L :=
  ((memLp_indicator_iff_restrict hV.compl.nullMeasurableSet).mpr (Lp.memLp G)).toLp
    (Vᶜ.indicator G)

lemma zeroExtendOff_ae_zero {L : ℝ} {V : Set R3} (hV : MeasurableSet V) (G : OffOuterL2 L V) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → zeroExtendOff hV G x = 0 := by
  filter_upwards [MemLp.coeFn_toLp
    ((memLp_indicator_iff_restrict hV.compl.nullMeasurableSet).mpr (Lp.memLp G))] with x hx hxV
  rw [zeroExtendOff, hx]
  simp [hxV]

lemma inner_zeroExtendOff {L : ℝ} {V : Set R3} (hV : MeasurableSet V) (G : OffOuterL2 L V)
    (U : H1Ambient L) : ⟪zeroExtendOff hV G, U⟫ = ⟪G, restrictOff L V U⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc ∫ x, ⟪zeroExtendOff hV G x, U x⟫ ∂(μBox3 L)
      = ∫ x, Vᶜ.indicator (fun x => ⟪(G x : E4), U x⟫) x ∂(μBox3 L) := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hV.compl.nullMeasurableSet).mpr (Lp.memLp G))] with x hx
        rw [zeroExtendOff, hx]
        by_cases hxV : x ∈ V <;> simp [hxV]
    _ = ∫ x in Vᶜ, ⟪(G x : E4), U x⟫ ∂(μBox3 L) :=
        integral_indicator hV.compl
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [LpToLpRestrictCLM_coeFn ℝ Vᶜ U] with x hx
        change _ = ⟪(G x : E4),
          (LpToLpRestrictCLM R3 (E4) ℝ (μBox3 L) 2 Vᶜ U) x⟫
        rw [hx]

/-- Jets of lifts of `C²` data, restricted to `Q_L \ V`. -/
noncomputable def liftRange {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (V : Set R3) :
    Submodule ℝ (OffOuterL2 L V) :=
  Submodule.span ℝ {y | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), y = restrictOff L V
    (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1}

lemma lift_embH1_zero {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    weakAnisoDirichletLiftMeas hL hc_min hE
      (embH1 L hL (0 : R3 → ℝ) ((contDiff_const : ContDiff ℝ 2 (0 : R3 → ℝ)).of_le
        (by norm_num))) = 0 := by
  have h := weakAnisoDirichletLiftMeas_smul hL hc_min hE 0 0
  simp only [zero_smul] at h
  rw [← h]
  congr 1
  exact embH1_zero L hL

/-- The span is already the set: lifts are linear in the datum. -/
lemma exists_of_mem_liftRange {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    {y : OffOuterL2 L V} (hy : y ∈ liftRange hL hc_min hE V) :
    ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), y = restrictOff L V
      (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, ?_⟩
    rw [lift_embH1_zero hL hc_min hE]; simp
  | add x y _ _ hx hy =>
    obtain ⟨g₁, hg₁, rfl⟩ := hx
    obtain ⟨g₂, hg₂, rfl⟩ := hy
    refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
    rw [← map_add, ← Submodule.coe_add, ← weakAnisoDirichletLiftMeas_add, ← embH1_add]
  | smul c x _ hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨c • g, hg.const_smul c, ?_⟩
    rw [← map_smul, ← Submodule.coe_smul, ← weakAnisoDirichletLiftMeas_smul, ← embH1_smul]

/-- **Runge density.** Every `v` with a `C²` trace that is `A`-harmonic away from the outer
region `V` is, on `Q_L \ V`, an `H¹` limit of lifts of `C²` boundary data (values and
gradients). -/
theorem runge_density {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1)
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
    have := runge_orthogonal hL hc_min hE hV hVc hVout hAV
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

end MathlibExt.Analysis.Scattering.RungeOuterSupport3D
