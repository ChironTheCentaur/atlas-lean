/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearCubicCalderon3D

/-!
# Inverse problem for `Δu = q u³` on the 3D cube: the boundary data determine `q` (AH79N, part 2)

`SemilinearCubicCalderon3D` solves the forward problem: for boundary data `F ∈ H¹(Q_L)` with
small harmonic lift there is exactly one small weak solution `u_F` of `Δu = q u³`,
`u_F - F ∈ H¹₀(Q_L)`. This file defines the weak Dirichlet-to-Neumann pairing
`Λ_q(F)(G) = ∫ ∇u_F · ∇G + ∫ q u_F³ G` and proves that it determines a bounded measurable
potential `q` almost everywhere on the cube, by higher-order linearization
(Kurylev–Lassas–Uhlmann; Feizmohammadi–Oksanen, J. Differential Equations 2020;
Lassas–Liimatainen–Lin–Salo, Rev. Mat. Iberoam. 2021).

## Main results

* `IsHarm`, `harmLift_embH1_of_isHarm`, `memLp_val_harmLift_of_isHarm`: a `C²` function that
  is weakly harmonic is its own harmonic lift, so its lift has value in `L⁴(Q_L)`; this
  discharges the `L⁴` hypothesis of the forward problem for such data
  (`exists_unique_smallSol_of_isHarm`). Every `C²` function with `Δh = 0` pointwise is
  weakly harmonic (`isHarm_of_div_eq_zero`).
* `solCubic`, `dtnCubic`: the small solution and the weak DtN pairing;
  `dtnCubic_add_H10` shows the pairing only sees `G` modulo `H¹₀(Q_L)`.
* `abs_dtnCubic_smul_sub_le` (**the `ε³` expansion**):
  `|Λ_q(εF)(G) - ε D(H_F, G) - ε³ ∫ q H_F³ G| ≤ C |ε|⁵` for weakly harmonic `G`, with `C`
  depending on `q` only through its bound `M`.
* `integral_cubic_eq_of_dtnCubic_eq`: equal pairings give `∫ q₁ H_F³ G = ∫ q₂ H_F³ G`.
* `integral_mul_eq_of_cubic_eq` (polarization with constants) and the real Calderón
  exponentials `e^{μ·x} cos(k·x)`, `e^{μ·x} sin(k·x)` (`μ ⊥ k`, `|μ| = |k|`), giving
  `∫ q₁ cos(ξ·x) = ∫ q₂ cos(ξ·x)` and the same for `sin` for every `ξ`.
* `ae_eq_of_integral_cos_sin_eq`: then `q₁ = q₂` a.e. on `Q_L` (Fourier/Plancherel).
* **`semilinear_cubic_calderon_uniqueness`**: if `Λ_{q₁}(εF)(G) = Λ_{q₂}(εF)(G)` for all
  `C²` weakly harmonic `F`, `G` and all admissible scalings `ε`, then `q₁ = q₂` a.e. on `Q_L`;
  `semilinear_cubic_calderon_uniqueness_all` is the same with all admissible data.

## Scope

Full data on `∂Q_L` (no partial data), the cube `Q_L`, the cubic nonlinearity `q u³`, and
small data, which is all the method needs. The DtN map is the weak pairing; no normal
derivative or trace space is constructed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D

open MeasureTheory Filter Topology Set FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SemilinearCubicCalderon3D

/-! ## Section 1: weakly harmonic `C²` functions are their own harmonic lift -/

section Harmonic

/-- The constant identity coefficient matrix. -/
def idMat : AnisoMatR 3 := fun _ => 1

theorem isAnisoElliptic_idMat : IsAnisoElliptic 1 1 idMat := by
  intro x
  refine ⟨Matrix.isSymm_one, fun v => ?_⟩
  simp [idMat, Matrix.one_mulVec, dotProduct, sq]

theorem dirForm_eq_h1AnisoBilin (L : ℝ) (u v : H1Box3 L) :
    dirForm L u v = h1AnisoBilin L idMat u v := by
  rw [dirForm_apply, MeasureTheory.L2.inner_def]
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1, gradProjCLM.coeFn_compLp v.1] with x hu hv
  change ⟪(gradProjCLM.compLp u.1) x, (gradProjCLM.compLp v.1) x⟫ = _
  rw [hu, hv, EuclideanSpace.inner_eq_star_dotProduct]
  have hg : ∀ a : EuclideanSpace ℝ (Fin 4), (gradProjCLM a).ofLp = fun i : Fin 3 => a i.succ :=
    fun a => rfl
  simp only [hg, star_trivial, idMat, Matrix.one_mulVec]
  exact dotProduct_comm _ _

variable {L : ℝ} (hL : 0 < L)

/-- `h` is `C²` and weakly harmonic on `Q_L`: `∫ ∇h · ∇v = 0` for every `v ∈ H¹₀(Q_L)`. -/
structure IsHarm (L : ℝ) (hL : 0 < L) (h : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 h
  harm : ∀ v ∈ H10Box3 L hL, dirForm L (embH1 L hL h (smooth.of_le (by norm_num))) v = 0

/-- A `C²` function with `Δh = 0` pointwise is weakly harmonic (Green's identity). -/
theorem isHarm_of_div_eq_zero {h : R3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hΔ : ∀ x, divAnisoOpR idMat h x = 0) : IsHarm L hL h := by
  refine ⟨hh, fun v hv => ?_⟩
  rw [dirForm_eq_h1AnisoBilin, h1AnisoBilin_embH1_eq_neg_div (A := idMat) hL one_pos
    (fun i j => contDiff_const) isAnisoElliptic_idMat hh hv]
  simp [hΔ]

theorem isHarm_const (c : ℝ) : IsHarm L hL (fun _ => c) :=
  isHarm_of_div_eq_zero hL contDiff_const fun x => by simp [divAnisoOpR, gradVec]

theorem IsHarm.add {h g : R3 → ℝ} (hh : IsHarm L hL h) (hg : IsHarm L hL g) :
    IsHarm L hL (h + g) := by
  refine ⟨hh.smooth.add hg.smooth, fun v hv => ?_⟩
  rw [embH1_add hL (hh.smooth.of_le (by norm_num)) (hg.smooth.of_le (by norm_num)), map_add,
    add_apply, hh.harm v hv, hg.harm v hv, add_zero]

theorem IsHarm.smul {h : R3 → ℝ} (hh : IsHarm L hL h) (c : ℝ) : IsHarm L hL (c • h) := by
  refine ⟨hh.smooth.const_smul c, fun v hv => ?_⟩
  rw [embH1_smul hL c (hh.smooth.of_le (by norm_num)), map_smul,
    smul_apply, hh.harm v hv, smul_zero]

/-- A weakly harmonic `C²` function is its own harmonic lift. -/
theorem harmLift_embH1_of_isHarm {h : R3 → ℝ} (hh : IsHarm L hL h) :
    harmLift hL (embH1 L hL h (hh.smooth.of_le (by norm_num))) =
      embH1 L hL h (hh.smooth.of_le (by norm_num)) :=
  (eq_harmLift hL (by rw [sub_self]; exact (H10Box3 L hL).zero_mem) hh.harm).symm

/-- Continuous functions are in every `Lᵖ(Q_L)`. -/
theorem memLp_μBox3_of_continuous (L : ℝ) (p : ℝ≥0∞) {f : R3 → ℝ} (hf : Continuous f) :
    MemLp f p (μBox3 L) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => hC x (boxSetND_subset_closedBox3 L hx)

theorem val_embH1_ae {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) :
    val L (embH1 L hL h hh) =ᵐ[μBox3 L] h :=
  h1ValLp_embH1_ae hL hh

/-- **The harmonic lift of smooth harmonic data lies in `L⁴(Q_L)`.** -/
theorem memLp_val_harmLift_of_isHarm {h : R3 → ℝ} (hh : IsHarm L hL h) (p : ℝ≥0∞) :
    MemLp (val L (harmLift hL (embH1 L hL h (hh.smooth.of_le (by norm_num))))) p (μBox3 L) := by
  rw [harmLift_embH1_of_isHarm hL hh]
  exact (memLp_μBox3_of_continuous L p hh.smooth.continuous).ae_eq (val_embH1_ae hL _).symm

/-- **Forward problem for smooth harmonic data, with no `L⁴` hypothesis.** -/
theorem exists_unique_smallSol_of_isHarm {M : ℝ} {q : R3 → ℝ} (hq : IsBddPot L M q)
    {h : R3 → ℝ} (hh : IsHarm L hL h)
    (hs : SmallData (val L (harmLift hL (embH1 L hL h (hh.smooth.of_le (by norm_num))))) L M) :
    ∃! u : H1Box3 L, u - embH1 L hL h (hh.smooth.of_le (by norm_num)) ∈ H10Box3 L hL ∧
      ‖u - harmLift hL (embH1 L hL h (hh.smooth.of_le (by norm_num)))‖ ≤
        n4 (μBox3 L) (val L (harmLift hL (embH1 L hL h (hh.smooth.of_le (by norm_num))))) ∧
      ∀ v ∈ H10Box3 L hL, dirForm L u v +
        ∫ x, q x * (val L u x * val L u x * (val L u x * val L v x)) ∂(μBox3 L) = 0 :=
  exists_unique_smallSol hL hq _ (memLp_val_harmLift_of_isHarm hL hh 4) hs

end Harmonic

/-! ## Section 2: Lipschitz bound for the cubic integral against an `L⁴` function -/

section CubicDifference

variable {L M : ℝ} {q : R3 → ℝ}

/-- `|∫ q a³ φ - ∫ q b³ φ| ≤ M ‖a - b‖₄ (‖a‖₄ + ‖b‖₄)² ‖φ‖₄`. -/
theorem abs_integral_cubic_sub_le (hq : IsBddPot L M q) {a b φ : R3 → ℝ}
    (ha : MemLp a 4 (μBox3 L)) (hb : MemLp b 4 (μBox3 L)) (hφ : MemLp φ 4 (μBox3 L)) :
    |∫ x, q x * (a x * a x * (a x * φ x)) ∂(μBox3 L) -
        ∫ x, q x * (b x * b x * (b x * φ x)) ∂(μBox3 L)| ≤
      M * n4 (μBox3 L) (a - b) * (n4 (μBox3 L) a + n4 (μBox3 L) b) ^ 2 * n4 (μBox3 L) φ := by
  have hd : MemLp (a - b) 4 (μBox3 L) := ha.sub hb
  have hM := hq.nonneg
  let μ := μBox3 L
  have hna := n4_nonneg (μ := μ) a
  have hnb := n4_nonneg (μ := μ) b
  have hnd := n4_nonneg (μ := μ) (a - b)
  have hfn := n4_nonneg (μ := μ) φ
  have h1 := abs_integral_mul4_le hM hq.meas hq.bound hd ha ha hφ
  have h2 := abs_integral_mul4_le hM hq.meas hq.bound hd hb ha hφ
  have h3 := abs_integral_mul4_le hM hq.meas hq.bound hd hb hb hφ
  have hsplit : ∫ x, q x * (a x * a x * (a x * φ x)) ∂μ - ∫ x, q x * (b x * b x * (b x * φ x)) ∂μ =
      ∫ x, q x * ((a - b) x * a x * (a x * φ x)) ∂μ +
        ∫ x, q x * ((a - b) x * b x * (a x * φ x)) ∂μ +
        ∫ x, q x * ((a - b) x * b x * (b x * φ x)) ∂μ := by
    rw [← integral_sub (integrable_cubic hq ha hφ) (integrable_cubic hq hb hφ),
      ← integral_add h1.1 h2.1]
    have e := integral_add (μ := μBox3 L) (f := fun x => q x * ((a - b) x * a x * (a x * φ x)) +
      q x * ((a - b) x * b x * (a x * φ x))) (h1.1.add h2.1) h3.1
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add h1.2 h2.2) h3.2).trans ?_
  set A := n4 μ a; set Bn := n4 μ b; set D := n4 μ (a - b); set Fn := n4 μ φ
  have : M * D * (A + Bn) ^ 2 * Fn - (M * (D * A * (A * Fn)) + M * (D * Bn * (A * Fn)) +
      M * (D * Bn * (Bn * Fn))) = M * D * (A * Bn) * Fn := by ring
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM hnd) (mul_nonneg hna hnb)) hfn]

end CubicDifference

/-! ## Section 3: the small solution and the weak Dirichlet-to-Neumann pairing -/

section DtN

variable {L : ℝ} (hL : 0 < L) {M : ℝ} {q : R3 → ℝ} (hq : IsBddPot L M q)

/-- Admissible boundary data: the harmonic lift is in `L⁴` and small. -/
def Admissible (L M : ℝ) (hL : 0 < L) (F : H1Box3 L) : Prop :=
  MemLp (val L (harmLift hL F)) 4 (μBox3 L) ∧ SmallData (val L (harmLift hL F)) L M

open Classical in
/-- The small weak solution `u_F` of `Δu = q u³`, `u - F ∈ H¹₀` (zero for inadmissible data). -/
def solCubic (F : H1Box3 L) : H1Box3 L :=
  if h : Admissible L M hL F then (exists_unique_smallSol hL hq F h.1 h.2).exists.choose else 0

theorem solCubic_spec {F : H1Box3 L} (h : Admissible L M hL F) :
    solCubic hL hq F - F ∈ H10Box3 L hL ∧
      ‖solCubic hL hq F - harmLift hL F‖ ≤ n4 (μBox3 L) (val L (harmLift hL F)) ∧
      ∀ v ∈ H10Box3 L hL, dirForm L (solCubic hL hq F) v +
        ∫ x, q x * (val L (solCubic hL hq F) x * val L (solCubic hL hq F) x *
          (val L (solCubic hL hq F) x * val L v x)) ∂(μBox3 L) = 0 := by
  unfold solCubic
  split_ifs
  exact (exists_unique_smallSol hL hq F h.1 h.2).exists.choose_spec

attribute [irreducible] solCubic

/-- The weak DtN pairing `Λ_q(F)(G) = ∫ ∇u_F · ∇G + ∫ q u_F³ G`. -/
def dtnCubic (F G : H1Box3 L) : ℝ :=
  dirForm L (solCubic hL hq F) G +
    ∫ x, q x * (val L (solCubic hL hq F) x * val L (solCubic hL hq F) x *
      (val L (solCubic hL hq F) x * val L G x)) ∂(μBox3 L)

/-- Decomposition `u_F = H_F + w` with `w ∈ H¹₀`, `‖w‖ ≤ ‖H_F‖₄` and the cubic bound
`‖w‖ ≤ K ((1 + C₄) ‖H_F‖₄)³`. -/
theorem solCubic_decomp {F : H1Box3 L} (hA : Admissible L M hL F) :
    ∃ w : H10Box3 L hL, solCubic hL hq F = harmLift hL F + w ∧
      ‖w‖ ≤ n4 (μBox3 L) (val L (harmLift hL F)) ∧
      ‖w‖ ≤ contrK L M * ((1 + C4 L) * n4 (μBox3 L) (val L (harmLift hL F))) ^ 3 ∧
      ∀ v : H10Box3 L hL, dirForm0 L hL w v = -cubicFun hL hq (memLp_shift hL hA.1 w) v := by
  obtain ⟨h1, h2, h3⟩ := solCubic_spec hL hq hA
  have hmem : solCubic hL hq F - harmLift hL F ∈ H10Box3 L hL := by
    have := sub_mem h1 (harmLift_sub_mem hL F)
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨w, hw⟩ : ∃ w : H10Box3 L hL, (w : H1Box3 L) = solCubic hL hq F - harmLift hL F :=
    ⟨⟨_, hmem⟩, rfl⟩
  have huw : solCubic hL hq F = harmLift hL F + w := by rw [hw]; abel
  have hweq : ∀ v : H10Box3 L hL,
      dirForm0 L hL w v = -cubicFun hL hq (memLp_shift hL hA.1 w) v := by
    intro v
    have e := h3 v v.2
    have hint : ∫ x, q x * (val L (harmLift hL F + w) x * val L (harmLift hL F + w) x *
        (val L (harmLift hL F + w) x * val L v x)) ∂(μBox3 L) =
        cubicFun hL hq (memLp_shift hL hA.1 w) v := by
      rw [cubicFun_apply]
      refine integral_congr_ae ?_
      filter_upwards [val_add (harmLift hL F) (w : H1Box3 L)] with x hx
      rw [hx]
    have hD : dirForm L (harmLift hL F + (w : H1Box3 L)) v =
        dirForm L (harmLift hL F) v + dirForm L w v := by
      rw [map_add]; rfl
    have h0 : dirForm0 L hL w v = dirForm L w v := dirForm0_apply hL w v
    rw [huw, hD, dirForm_harmLift hL F v.2, hint, ← h0] at e
    linarith
  have hball : ‖w‖ ≤ n4 (μBox3 L) (val L (harmLift hL F)) := by
    change ‖(w : H1Box3 L)‖ ≤ _; rw [hw]; exact h2
  refine ⟨w, huw, hball, ?_, hweq⟩
  have hb := norm_le_of_dirForm0_eq hL (ℓ := -cubicFun hL hq (memLp_shift hL hA.1 w))
    fun v => (hweq v).trans (neg_apply _ _).symm
  have hc : ‖w‖ ≤ contrK L M * n4 (μBox3 L) (val L (harmLift hL F) + val L w) ^ 3 := by
    calc ‖w‖ ≤ (1 + L ^ 2 / 12) * ‖-cubicFun hL hq (memLp_shift hL hA.1 w)‖ := hb
      _ ≤ (1 + L ^ 2 / 12) * (M * n4 (μBox3 L) (val L (harmLift hL F) + val L w) ^ 3 * C4 L) := by
          rw [ContinuousLinearMap.opNorm_neg]; gcongr; exact norm_cubicFun_le hL hq _
      _ = contrK L M * n4 (μBox3 L) (val L (harmLift hL F) + val L w) ^ 3 := by
          unfold contrK; ring
  refine hc.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n4_nonneg _)
    (n4_shift_le_ball hL hA.1 hball) 3) (contrK_nonneg hq)

theorem memLp_val_solCubic {F : H1Box3 L} (hA : Admissible L M hL F) :
    MemLp (val L (solCubic hL hq F)) 4 (μBox3 L) := by
  obtain ⟨w, huw, -⟩ := solCubic_decomp hL hq hA
  rw [huw]
  exact (memLp_shift hL hA.1 w).ae_eq (val_add _ _).symm

/-- The pairing only depends on `G` modulo `H¹₀(Q_L)`, i.e. on the boundary values of `G`. -/
theorem dtnCubic_add_H10 {F G v : H1Box3 L} (hA : Admissible L M hL F)
    (hG : MemLp (val L G) 4 (μBox3 L)) (hv : v ∈ H10Box3 L hL) :
    dtnCubic hL hq F (G + v) = dtnCubic hL hq F G := by
  have hu := memLp_val_solCubic hL hq hA
  have hvm : MemLp (val L v) 4 (μBox3 L) := memLp_val_of_mem hL hv
  have e := (solCubic_spec hL hq hA).2.2 v hv
  unfold dtnCubic
  have hint : ∫ x, q x * (val L (solCubic hL hq F) x * val L (solCubic hL hq F) x *
        (val L (solCubic hL hq F) x * val L (G + v) x)) ∂(μBox3 L) =
      ∫ x, q x * (val L (solCubic hL hq F) x * val L (solCubic hL hq F) x *
        (val L (solCubic hL hq F) x * val L G x)) ∂(μBox3 L) +
      ∫ x, q x * (val L (solCubic hL hq F) x * val L (solCubic hL hq F) x *
        (val L (solCubic hL hq F) x * val L v x)) ∂(μBox3 L) := by
    rw [← integral_add (integrable_cubic hq hu hG) (integrable_cubic hq hu hvm)]
    refine integral_congr_ae ?_
    filter_upwards [val_add G v] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [hint, map_add]
  linarith

end DtN

/-! ## Section 4: the `ε³` expansion of the DtN pairing -/

section Expansion

variable {L : ℝ} (hL : 0 < L) {M : ℝ} {q : R3 → ℝ} (hq : IsBddPot L M q)

/-- The remainder constant `M C₄ K (1 + C₄)³ (2 + C₄)² ‖a‖₄⁵ ‖g‖₄` (depends on `q` only through
`M`). -/
def remConst (L M : ℝ) (a g : R3 → ℝ) : ℝ :=
  M * C4 L * contrK L M * (1 + C4 L) ^ 3 * (2 + C4 L) ^ 2 * n4 (μBox3 L) a ^ 5 *
    n4 (μBox3 L) g

theorem val_harmLift_smul (ε : ℝ) (F : H1Box3 L) :
    val L (harmLift hL (ε • F)) =ᵐ[μBox3 L] ε • val L (harmLift hL F) := by
  rw [harmLift_smul]; exact val_smul _ _

theorem n4_val_harmLift_smul (ε : ℝ) (F : H1Box3 L) :
    n4 (μBox3 L) (val L (harmLift hL (ε • F))) = |ε| * n4 (μBox3 L) (val L (harmLift hL F)) := by
  rw [n4_congr (val_harmLift_smul hL ε F), n4_smul]

theorem admissible_smul {F : H1Box3 L} (hH : MemLp (val L (harmLift hL F)) 4 (μBox3 L))
    {ε : ℝ}
    (hs : 8 * contrK L M * (1 + C4 L) ^ 3 * (|ε| * n4 (μBox3 L) (val L (harmLift hL F))) ^ 2 ≤ 1) :
    Admissible L M hL (ε • F) := by
  refine ⟨(hH.const_smul ε).ae_eq (val_harmLift_smul hL ε F).symm, ?_⟩
  unfold SmallData
  rwa [n4_val_harmLift_smul]

/-- **The `ε³` expansion.** For `F` with harmonic lift `H_F ∈ L⁴`, weakly harmonic `G ∈ L⁴`
and admissible `εF`:
`|Λ_q(εF)(G) - ε D(H_F, G) - ε³ ∫ q H_F³ G| ≤ C |ε|⁵`. -/
theorem abs_dtnCubic_smul_sub_le {F G : H1Box3 L}
    (hG : ∀ v ∈ H10Box3 L hL, dirForm L G v = 0) (hGm : MemLp (val L G) 4 (μBox3 L))
    {ε : ℝ} (hA : Admissible L M hL (ε • F)) :
    |dtnCubic hL hq (ε • F) G - ε * dirForm L (harmLift hL F) G -
        ε ^ 3 * ∫ x, q x * (val L (harmLift hL F) x * val L (harmLift hL F) x *
          (val L (harmLift hL F) x * val L G x)) ∂(μBox3 L)| ≤
      remConst L M (val L (harmLift hL F)) (val L G) * |ε| ^ 5 := by
  obtain ⟨w, huw, hball, hcub, -⟩ := solCubic_decomp hL hq hA
  set a0 := val L (harmLift hL F)
  set g := val L G
  set a' := val L (harmLift hL (ε • F))
  set A := n4 (μBox3 L) a0
  have hA0 : 0 ≤ A := n4_nonneg _
  have hC := C4_nonneg L
  have hK := contrK_nonneg hq
  have hM := hq.nonneg
  have hgn := n4_nonneg (μ := μBox3 L) g
  have hna' : n4 (μBox3 L) a' = |ε| * A := n4_val_harmLift_smul hL ε F
  have hε0 := abs_nonneg ε
  -- the Dirichlet part
  have hdir : dirForm L (solCubic hL hq (ε • F)) G = ε * dirForm L (harmLift hL F) G := by
    rw [huw, map_add, add_apply, dirForm_symm (w : H1Box3 L) G,
      hG w w.2, add_zero, harmLift_smul, map_smul, smul_apply, smul_eq_mul]
  -- the cubic part
  have hcongr : ∫ x, q x * (val L (solCubic hL hq (ε • F)) x * val L (solCubic hL hq (ε • F)) x *
        (val L (solCubic hL hq (ε • F)) x * g x)) ∂(μBox3 L) =
      ∫ x, q x * ((a' + val L w) x * (a' + val L w) x * ((a' + val L w) x * g x)) ∂(μBox3 L) := by
    refine integral_congr_ae ?_
    filter_upwards [val_add (harmLift hL (ε • F)) (w : H1Box3 L)] with x hx
    rw [huw, hx]
  have hlead : ∫ x, q x * (a' x * a' x * (a' x * g x)) ∂(μBox3 L) =
      ε ^ 3 * ∫ x, q x * (a0 x * a0 x * (a0 x * g x)) ∂(μBox3 L) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [val_harmLift_smul hL ε F] with x hx
    have hx' : a' x = ε * a0 x := hx
    rw [hx']; ring
  have ha' : MemLp a' 4 (μBox3 L) := hA.1
  have hdiff := abs_integral_cubic_sub_le hq (memLp_shift hL ha' w) ha' hGm
  rw [add_sub_cancel_left, hlead] at hdiff
  have hw3 : ‖w‖ ≤ contrK L M * (1 + C4 L) ^ 3 * A ^ 3 * |ε| ^ 3 := by
    refine hcub.trans (le_of_eq ?_)
    rw [hna']; ring
  have hvw : n4 (μBox3 L) (val L w) ≤ C4 L * (contrK L M * (1 + C4 L) ^ 3 * A ^ 3 * |ε| ^ 3) :=
    (n4_val_le_of_mem hL w.2).trans (mul_le_mul_of_nonneg_left hw3 hC)
  have hsum : n4 (μBox3 L) (a' + val L w) + n4 (μBox3 L) a' ≤ (2 + C4 L) * (|ε| * A) := by
    have := n4_shift_le_ball hL ha' hball
    rw [hna'] at this ⊢; linarith
  have hsum0 : 0 ≤ n4 (μBox3 L) (a' + val L w) + n4 (μBox3 L) a' :=
    add_nonneg (n4_nonneg _) (n4_nonneg _)
  have hbound : M * n4 (μBox3 L) (val L w) *
        (n4 (μBox3 L) (a' + val L w) + n4 (μBox3 L) a') ^ 2 * n4 (μBox3 L) g ≤
      remConst L M a0 g * |ε| ^ 5 := by
    calc M * n4 (μBox3 L) (val L w) *
          (n4 (μBox3 L) (a' + val L w) + n4 (μBox3 L) a') ^ 2 * n4 (μBox3 L) g
        ≤ M * (C4 L * (contrK L M * (1 + C4 L) ^ 3 * A ^ 3 * |ε| ^ 3)) *
            ((2 + C4 L) * (|ε| * A)) ^ 2 * n4 (μBox3 L) g := by
          gcongr
      _ = remConst L M a0 g * |ε| ^ 5 := by unfold remConst; ring
  unfold dtnCubic
  rw [hdir, hcongr]
  have : ε * dirForm L (harmLift hL F) G +
      ∫ x, q x * ((a' + val L w) x * (a' + val L w) x * ((a' + val L w) x * g x)) ∂(μBox3 L) -
        ε * dirForm L (harmLift hL F) G -
      ε ^ 3 * ∫ x, q x * (a0 x * a0 x * (a0 x * g x)) ∂(μBox3 L) =
      ∫ x, q x * ((a' + val L w) x * (a' + val L w) x * ((a' + val L w) x * g x)) ∂(μBox3 L) -
        ε ^ 3 * ∫ x, q x * (a0 x * a0 x * (a0 x * g x)) ∂(μBox3 L) := by ring
  rw [this]
  exact hdiff.trans hbound

/-- **Third-order linearization.** If the DtN pairings of `q₁` and `q₂` agree on `(εF, G)` for
all admissible `εF`, then `∫ q₁ H_F³ G = ∫ q₂ H_F³ G`. -/
theorem integral_cubic_eq_of_dtnCubic_eq {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂) {F G : H1Box3 L} (hH : MemLp (val L (harmLift hL F)) 4 (μBox3 L))
    (hG : ∀ v ∈ H10Box3 L hL, dirForm L G v = 0) (hGm : MemLp (val L G) 4 (μBox3 L))
    (hdtn : ∀ ε : ℝ, Admissible L M hL (ε • F) →
      dtnCubic hL hq₁ (ε • F) G = dtnCubic hL hq₂ (ε • F) G) :
    ∫ x, q₁ x * (val L (harmLift hL F) x * val L (harmLift hL F) x *
        (val L (harmLift hL F) x * val L G x)) ∂(μBox3 L) =
      ∫ x, q₂ x * (val L (harmLift hL F) x * val L (harmLift hL F) x *
        (val L (harmLift hL F) x * val L G x)) ∂(μBox3 L) := by
  set I₁ := ∫ x, q₁ x * (val L (harmLift hL F) x * val L (harmLift hL F) x *
    (val L (harmLift hL F) x * val L G x)) ∂(μBox3 L)
  set I₂ := ∫ x, q₂ x * (val L (harmLift hL F) x * val L (harmLift hL F) x *
    (val L (harmLift hL F) x * val L G x)) ∂(μBox3 L)
  set A := n4 (μBox3 L) (val L (harmLift hL F))
  set c := remConst L M (val L (harmLift hL F)) (val L G)
  set S := 8 * contrK L M * (1 + C4 L) ^ 3
  -- smallness for small `ε`
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S * (|ε| * A) ^ 2 ≤ 1 := by
    have ht : Tendsto (fun ε : ℝ => S * (|ε| * A) ^ 2) (𝓝 0) (𝓝 (S * (|0| * A) ^ 2)) :=
      ((continuous_const.mul ((continuous_abs.mul continuous_const).pow 2)).tendsto 0)
    simp only [abs_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at ht
    exact nhdsWithin_le_nhds ((ht.eventually (gt_mem_nhds zero_lt_one)).mono fun ε h => h.le)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |I₁ - I₂| ≤ 2 * c * ε ^ 2 := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hs (hε : 0 < ε)
    have hA := admissible_smul hL hH hs
    have e₁ := abs_dtnCubic_smul_sub_le hL hq₁ hG hGm hA
    have e₂ := abs_dtnCubic_smul_sub_le hL hq₂ hG hGm hA
    rw [hdtn ε hA] at e₁
    have habs : |ε| = ε := abs_of_pos hε
    rw [habs] at e₁ e₂
    have htri : |ε ^ 3 * (I₁ - I₂)| ≤ 2 * c * ε ^ 5 := by
      have := abs_sub (dtnCubic hL hq₂ (ε • F) G - ε * dirForm L (harmLift hL F) G - ε ^ 3 * I₂)
        (dtnCubic hL hq₂ (ε • F) G - ε * dirForm L (harmLift hL F) G - ε ^ 3 * I₁)
      have heq : ε ^ 3 * (I₁ - I₂) =
          (dtnCubic hL hq₂ (ε • F) G - ε * dirForm L (harmLift hL F) G - ε ^ 3 * I₂) -
          (dtnCubic hL hq₂ (ε • F) G - ε * dirForm L (harmLift hL F) G - ε ^ 3 * I₁) := by ring
      rw [heq]; linarith
    rw [abs_mul, abs_of_pos (pow_pos hε 3)] at htri
    have h3 : 0 < ε ^ 3 := pow_pos hε 3
    have : ε ^ 3 * |I₁ - I₂| ≤ ε ^ 3 * (2 * c * ε ^ 2) := by
      calc ε ^ 3 * |I₁ - I₂| ≤ 2 * c * ε ^ 5 := htri
        _ = ε ^ 3 * (2 * c * ε ^ 2) := by ring
    exact le_of_mul_le_mul_left this h3
  have hlim : Tendsto (fun ε : ℝ => 2 * c * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * c * ε ^ 2) (𝓝 0) (𝓝 (2 * c * 0 ^ 2)) :=
      ((continuous_const.mul (continuous_id.pow 2)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 : |I₁ - I₂| ≤ 0 := ge_of_tendsto hlim hev
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end Expansion

/-! ## Section 5: polarization with constants -/

section Polarization

variable {L : ℝ} (hL : 0 < L) {M : ℝ}

theorem integrable_pot_mul {q : R3 → ℝ} (hq : IsBddPot L M q) {f : R3 → ℝ} (hf : Continuous f) :
    Integrable (fun x => q x * f x) (μBox3 L) :=
  (memLp_one_iff_integrable.1 (memLp_μBox3_of_continuous L 1 hf)).bdd_mul hq.meas
    (hq.bound.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- From the cubic identities `∫ q₁ h³ g = ∫ q₂ h³ g` for all weakly harmonic `h, g`, the
quadratic ones `∫ q₁ h g = ∫ q₂ h g` follow, by `(1 + h)³ + (-1 + h)³ - 2 h³ = 6 h`. -/
theorem integral_mul_eq_of_cubic_eq {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂)
    (hcub : ∀ h g : R3 → ℝ, IsHarm L hL h → IsHarm L hL g →
      ∫ x, q₁ x * (h x * h x * (h x * g x)) ∂(μBox3 L) =
        ∫ x, q₂ x * (h x * h x * (h x * g x)) ∂(μBox3 L))
    {h g : R3 → ℝ} (hh : IsHarm L hL h) (hg : IsHarm L hL g) :
    ∫ x, q₁ x * (h x * g x) ∂(μBox3 L) = ∫ x, q₂ x * (h x * g x) ∂(μBox3 L) := by
  have key : ∀ q : R3 → ℝ, IsBddPot L M q →
      6 * ∫ x, q x * (h x * g x) ∂(μBox3 L) =
        ∫ x, q x * ((1 + h x) * (1 + h x) * ((1 + h x) * g x)) ∂(μBox3 L) +
        ∫ x, q x * ((-1 + h x) * (-1 + h x) * ((-1 + h x) * g x)) ∂(μBox3 L) -
        2 * ∫ x, q x * (h x * h x * (h x * g x)) ∂(μBox3 L) := by
    intro q hq
    have hc := hh.smooth.continuous
    have hgc := hg.smooth.continuous
    have i1 := integrable_pot_mul hq
      (f := fun x => (1 + h x) * (1 + h x) * ((1 + h x) * g x)) (by fun_prop)
    have i2 := integrable_pot_mul hq
      (f := fun x => (-1 + h x) * (-1 + h x) * ((-1 + h x) * g x)) (by fun_prop)
    have i3 := integrable_pot_mul hq (f := fun x => h x * h x * (h x * g x)) (by fun_prop)
    calc 6 * ∫ x, q x * (h x * g x) ∂(μBox3 L)
        = ∫ x, (q x * ((1 + h x) * (1 + h x) * ((1 + h x) * g x)) +
            q x * ((-1 + h x) * (-1 + h x) * ((-1 + h x) * g x)) -
            2 * (q x * (h x * h x * (h x * g x)))) ∂(μBox3 L) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only; ring
      _ = ∫ x, (q x * ((1 + h x) * (1 + h x) * ((1 + h x) * g x)) +
            q x * ((-1 + h x) * (-1 + h x) * ((-1 + h x) * g x))) ∂(μBox3 L) -
          ∫ x, 2 * (q x * (h x * h x * (h x * g x))) ∂(μBox3 L) :=
          integral_sub (i1.add i2) (i3.const_mul 2)
      _ = _ := by rw [integral_add i1 i2, integral_const_mul]
  have h1 : IsHarm L hL (fun x => 1 + h x) := (isHarm_const hL 1).add hL hh
  have h2 : IsHarm L hL (fun x => -1 + h x) := (isHarm_const hL (-1)).add hL hh
  have e := key q₁ hq₁
  rw [hcub _ _ h1 hg, hcub _ _ h2 hg, hcub _ _ hh hg, ← key q₂ hq₂] at e
  linarith

end Polarization

/-! ## Section 6: real Calderón exponentials -/

section Exponentials

/-- `e^{μ·x} cos(k·x)`. -/
def expC (μ k : R3) (x : R3) : ℝ := Real.exp ⟪μ, x⟫ * Real.cos ⟪k, x⟫

/-- `e^{μ·x} sin(k·x)`. -/
def expS (μ k : R3) (x : R3) : ℝ := Real.exp ⟪μ, x⟫ * Real.sin ⟪k, x⟫

theorem hasFDerivAt_expC (μ k x : R3) :
    HasFDerivAt (expC μ k) (expC μ k x • innerSL ℝ μ - expS μ k x • innerSL ℝ k) x := by
  have h1 : HasFDerivAt (fun y => Real.exp ⟪μ, y⟫) (Real.exp ⟪μ, x⟫ • innerSL ℝ μ) x :=
    (innerSL ℝ μ).hasFDerivAt.exp
  have h2 : HasFDerivAt (fun y => Real.cos ⟪k, y⟫) (-Real.sin ⟪k, x⟫ • innerSL ℝ k) x :=
    (innerSL ℝ k).hasFDerivAt.cos
  change HasFDerivAt (fun y => Real.exp ⟪μ, y⟫ * Real.cos ⟪k, y⟫) _ x
  convert h1.mul h2 using 1
  ext v
  simp [expC, expS]
  ring

theorem hasFDerivAt_expS (μ k x : R3) :
    HasFDerivAt (expS μ k) (expS μ k x • innerSL ℝ μ + expC μ k x • innerSL ℝ k) x := by
  have h1 : HasFDerivAt (fun y => Real.exp ⟪μ, y⟫) (Real.exp ⟪μ, x⟫ • innerSL ℝ μ) x :=
    (innerSL ℝ μ).hasFDerivAt.exp
  have h2 : HasFDerivAt (fun y => Real.sin ⟪k, y⟫) (Real.cos ⟪k, x⟫ • innerSL ℝ k) x :=
    (innerSL ℝ k).hasFDerivAt.sin
  change HasFDerivAt (fun y => Real.exp ⟪μ, y⟫ * Real.sin ⟪k, y⟫) _ x
  convert h1.mul h2 using 1
  ext v
  simp [expC, expS]
  ring

theorem contDiff_expC (μ k : R3) : ContDiff ℝ 2 (expC μ k) :=
  (Real.contDiff_exp.comp (innerSL ℝ μ).contDiff).mul
    (Real.contDiff_cos.comp (innerSL ℝ k).contDiff)

theorem contDiff_expS (μ k : R3) : ContDiff ℝ 2 (expS μ k) :=
  (Real.contDiff_exp.comp (innerSL ℝ μ).contDiff).mul
    (Real.contDiff_sin.comp (innerSL ℝ k).contDiff)

theorem inner_single_eq (v : R3) (j : Fin 3) : ⟪v, EuclideanSpace.single j (1 : ℝ)⟫ = v j := by
  simp [EuclideanSpace.inner_single_right]

theorem gradVec_expC (μ k z : R3) (j : Fin 3) :
    gradVec (expC μ k) z j = μ j * expC μ k z - k j * expS μ k z := by
  unfold gradVec
  rw [(hasFDerivAt_expC μ k z).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_single_eq]
  ring

theorem gradVec_expS (μ k z : R3) (j : Fin 3) :
    gradVec (expS μ k) z j = μ j * expS μ k z + k j * expC μ k z := by
  unfold gradVec
  rw [(hasFDerivAt_expS μ k z).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_single_eq]
  ring

theorem inner_eq_sum3 (u v : R3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem divAnisoOpR_idMat_expC {μ k : R3} (hμk : ⟪μ, k⟫ = 0) (hnorm : ⟪μ, μ⟫ = ⟪k, k⟫)
    (x : R3) : divAnisoOpR idMat (expC μ k) x = 0 := by
  have hterm : ∀ i j : Fin 3,
      fderiv ℝ (fun z => idMat z i j * gradVec (expC μ k) z j) x (EuclideanSpace.single i 1) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j *
          (μ j * (μ i * expC μ k x - k i * expS μ k x) -
            k j * (μ i * expS μ k x + k i * expC μ k x)) := by
    intro i j
    have hfun : (fun z => idMat z i j * gradVec (expC μ k) z j) =
        fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (μ j * expC μ k z - k j * expS μ k z) := by
      funext z; rw [gradVec_expC]; rfl
    have hd : HasFDerivAt
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (μ j * expC μ k z - k j * expS μ k z))
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j •
          (μ j • (expC μ k x • innerSL ℝ μ - expS μ k x • innerSL ℝ k) -
            k j • (expS μ k x • innerSL ℝ μ + expC μ k x • innerSL ℝ k))) x :=
      (((hasFDerivAt_expC μ k x).const_mul (μ j)).sub
        ((hasFDerivAt_expS μ k x).const_mul (k j))).const_mul _
    rw [hfun, hd.fderiv]
    simp only [smul_apply, sub_apply,
      add_apply, smul_eq_mul, innerSL_apply_apply, inner_single_eq]
    ring
  unfold divAnisoOpR
  simp only [hterm]
  simp only [inner_eq_sum3] at hμk hnorm
  simp only [Fin.sum_univ_three, Matrix.one_apply]
  simp
  linear_combination (expC μ k x) * hnorm - 2 * (expS μ k x) * hμk

theorem divAnisoOpR_idMat_expS {μ k : R3} (hμk : ⟪μ, k⟫ = 0) (hnorm : ⟪μ, μ⟫ = ⟪k, k⟫)
    (x : R3) : divAnisoOpR idMat (expS μ k) x = 0 := by
  have hterm : ∀ i j : Fin 3,
      fderiv ℝ (fun z => idMat z i j * gradVec (expS μ k) z j) x (EuclideanSpace.single i 1) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j *
          (μ j * (μ i * expS μ k x + k i * expC μ k x) +
            k j * (μ i * expC μ k x - k i * expS μ k x)) := by
    intro i j
    have hfun : (fun z => idMat z i j * gradVec (expS μ k) z j) =
        fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (μ j * expS μ k z + k j * expC μ k z) := by
      funext z; rw [gradVec_expS]; rfl
    have hd : HasFDerivAt
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (μ j * expS μ k z + k j * expC μ k z))
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j •
          (μ j • (expS μ k x • innerSL ℝ μ + expC μ k x • innerSL ℝ k) +
            k j • (expC μ k x • innerSL ℝ μ - expS μ k x • innerSL ℝ k))) x :=
      (((hasFDerivAt_expS μ k x).const_mul (μ j)).add
        ((hasFDerivAt_expC μ k x).const_mul (k j))).const_mul _
    rw [hfun, hd.fderiv]
    simp only [smul_apply, sub_apply,
      add_apply, smul_eq_mul, innerSL_apply_apply, inner_single_eq]
    ring
  unfold divAnisoOpR
  simp only [hterm]
  simp only [inner_eq_sum3] at hμk hnorm
  simp only [Fin.sum_univ_three, Matrix.one_apply]
  simp
  linear_combination (expS μ k x) * hnorm + 2 * (expC μ k x) * hμk

variable {L : ℝ} (hL : 0 < L)

theorem isHarm_expC {μ k : R3} (hμk : ⟪μ, k⟫ = 0) (hnorm : ⟪μ, μ⟫ = ⟪k, k⟫) :
    IsHarm L hL (expC μ k) :=
  isHarm_of_div_eq_zero hL (contDiff_expC μ k) (divAnisoOpR_idMat_expC hμk hnorm)

theorem isHarm_expS {μ k : R3} (hμk : ⟪μ, k⟫ = 0) (hnorm : ⟪μ, μ⟫ = ⟪k, k⟫) :
    IsHarm L hL (expS μ k) :=
  isHarm_of_div_eq_zero hL (contDiff_expS μ k) (divAnisoOpR_idMat_expS hμk hnorm)

/-- Every `k ∈ ℝ³` has a partner `μ ⊥ k` with `|μ| = |k|`. -/
theorem exists_null_partner (k : R3) : ∃ μ : R3, ⟪μ, k⟫ = 0 ∧ ⟪μ, μ⟫ = ⟪k, k⟫ := by
  simp only [inner_eq_sum3]
  by_cases hab : k 0 ^ 2 + k 1 ^ 2 = 0
  · have h0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    refine ⟨!₂[k 2, 0, 0], ?_, ?_⟩ <;> simp [h0, h1]
  · have hpos : 0 < k 0 ^ 2 + k 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    set t := Real.sqrt ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / (k 0 ^ 2 + k 1 ^ 2))
    have ht : t ^ 2 = (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / (k 0 ^ 2 + k 1 ^ 2) :=
      Real.sq_sqrt (by positivity)
    refine ⟨!₂[-(t * k 1), t * k 0, 0], ?_, ?_⟩
    · simp; ring
    · have : t ^ 2 * (k 0 ^ 2 + k 1 ^ 2) = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
        rw [ht]; field_simp
      simp only [Fin.isValue, Matrix.cons_val_zero, mul_neg, neg_mul, neg_neg,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      linear_combination this

theorem expC_mul_sub (μ ξ x : R3) :
    expC μ ((1 / 2 : ℝ) • ξ) x * expC (-μ) ((1 / 2 : ℝ) • ξ) x -
        expS μ ((1 / 2 : ℝ) • ξ) x * expS (-μ) ((1 / 2 : ℝ) • ξ) x = Real.cos ⟪ξ, x⟫ := by
  have he : Real.exp ⟪μ, x⟫ * Real.exp ⟪-μ, x⟫ = 1 := by
    rw [inner_neg_left, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx : ⟪ξ, x⟫ = 2 * ⟪(1 / 2 : ℝ) • ξ, x⟫ := by rw [real_inner_smul_left]; ring
  rw [hx, Real.cos_two_mul]
  simp only [expC, expS]
  linear_combination (Real.cos ⟪(1 / 2 : ℝ) • ξ, x⟫ ^ 2 - Real.sin ⟪(1 / 2 : ℝ) • ξ, x⟫ ^ 2) *
    he - Real.sin_sq_add_cos_sq ⟪(1 / 2 : ℝ) • ξ, x⟫

theorem expC_mul_add (μ ξ x : R3) :
    expC μ ((1 / 2 : ℝ) • ξ) x * expS (-μ) ((1 / 2 : ℝ) • ξ) x +
        expS μ ((1 / 2 : ℝ) • ξ) x * expC (-μ) ((1 / 2 : ℝ) • ξ) x = Real.sin ⟪ξ, x⟫ := by
  have he : Real.exp ⟪μ, x⟫ * Real.exp ⟪-μ, x⟫ = 1 := by
    rw [inner_neg_left, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx : ⟪ξ, x⟫ = 2 * ⟪(1 / 2 : ℝ) • ξ, x⟫ := by rw [real_inner_smul_left]; ring
  rw [hx, Real.sin_two_mul]
  simp only [expC, expS]
  linear_combination (2 * Real.sin ⟪(1 / 2 : ℝ) • ξ, x⟫ * Real.cos ⟪(1 / 2 : ℝ) • ξ, x⟫) * he

/-- From `∫ q₁ h g = ∫ q₂ h g` for all weakly harmonic `h, g`, the cosine and sine moments of
`q₁` and `q₂` on `Q_L` agree at every frequency. -/
theorem integral_cos_sin_eq {M : ℝ} {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂)
    (hprod : ∀ h g : R3 → ℝ, IsHarm L hL h → IsHarm L hL g →
      ∫ x, q₁ x * (h x * g x) ∂(μBox3 L) = ∫ x, q₂ x * (h x * g x) ∂(μBox3 L)) (ξ : R3) :
    ∫ x, q₁ x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) = ∫ x, q₂ x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) ∧
      ∫ x, q₁ x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L) = ∫ x, q₂ x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L) := by
  set k : R3 := (1 / 2 : ℝ) • ξ
  obtain ⟨μ, hμk, hnorm⟩ := exists_null_partner k
  have hμk' : ⟪-μ, k⟫ = 0 := by rw [inner_neg_left, hμk, neg_zero]
  have hnorm' : ⟪-μ, -μ⟫ = ⟪k, k⟫ := by rw [inner_neg_neg, hnorm]
  have f1 := isHarm_expC hL hμk hnorm
  have f2 := isHarm_expS hL hμk hnorm
  have g1 := isHarm_expC hL hμk' hnorm'
  have g2 := isHarm_expS hL hμk' hnorm'
  have cont : ∀ (a b : R3 → ℝ), IsHarm L hL a → IsHarm L hL b → Continuous (fun x => a x * b x) :=
    fun a b ha hb => ha.smooth.continuous.mul hb.smooth.continuous
  have split : ∀ (q : R3 → ℝ), IsBddPot L M q → ∀ (a b c d : R3 → ℝ), IsHarm L hL a →
      IsHarm L hL b → IsHarm L hL c → IsHarm L hL d → ∀ s : ℝ,
      ∫ x, q x * (a x * b x + s * (c x * d x)) ∂(μBox3 L) =
        ∫ x, q x * (a x * b x) ∂(μBox3 L) + s * ∫ x, q x * (c x * d x) ∂(μBox3 L) := by
    intro q hq a b c d ha hb hc hd s
    rw [← integral_const_mul, ← integral_add (integrable_pot_mul hq (cont a b ha hb))
      ((integrable_pot_mul hq (cont c d hc hd)).const_mul s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  constructor
  · have e : ∀ q : R3 → ℝ, IsBddPot L M q → ∫ x, q x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) =
        ∫ x, q x * (expC μ k x * expC (-μ) k x) ∂(μBox3 L) +
          (-1) * ∫ x, q x * (expS μ k x * expS (-μ) k x) ∂(μBox3 L) := by
      intro q hq
      rw [← split q hq _ _ _ _ f1 g1 f2 g2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← expC_mul_sub μ ξ x]; ring
    rw [e q₁ hq₁, e q₂ hq₂, hprod _ _ f1 g1, hprod _ _ f2 g2]
  · have e : ∀ q : R3 → ℝ, IsBddPot L M q → ∫ x, q x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L) =
        ∫ x, q x * (expC μ k x * expS (-μ) k x) ∂(μBox3 L) +
          1 * ∫ x, q x * (expS μ k x * expC (-μ) k x) ∂(μBox3 L) := by
      intro q hq
      rw [← split q hq _ _ _ _ f1 g2 f2 g1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← expC_mul_add μ ξ x]; ring
    rw [e q₁ hq₁, e q₂ hq₂, hprod _ _ f1 g2, hprod _ _ f2 g1]

end Exponentials

/-! ## Section 7: vanishing cosine and sine moments force `q₁ = q₂` -/

section Fourier

variable {L M : ℝ}

theorem integrable_pot {q : R3 → ℝ} (hq : IsBddPot L M q) : Integrable q (μBox3 L) := by
  have := integrable_pot_mul (L := L) hq (f := fun _ => (1 : ℝ)) continuous_const
  simpa using this

/-- If two bounded potentials have the same cosine and sine moments on `Q_L` at every
frequency, they agree a.e. on `Q_L`. -/
theorem ae_eq_of_integral_cos_sin_eq {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂)
    (hcs : ∀ ξ : R3,
      ∫ x, q₁ x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) = ∫ x, q₂ x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) ∧
      ∫ x, q₁ x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L) = ∫ x, q₂ x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L)) :
    q₁ =ᵐ[μBox3 L] q₂ := by
  set S := boxSetND b3 L
  have hS : MeasurableSet S := measurableSet_boxSetND b3 L
  set δ : R3 → ℝ := fun x => q₁ x - q₂ x
  set f : R3 → ℂ := S.indicator fun x => ((δ x : ℝ) : ℂ)
  have hδm : AEStronglyMeasurable δ (μBox3 L) := hq₁.meas.sub hq₂.meas
  have hδb : ∀ᵐ x ∂(μBox3 L), ‖((δ x : ℝ) : ℂ)‖ ≤ 2 * M := by
    filter_upwards [hq₁.bound, hq₂.bound] with x h1 h2
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |q₁ x - q₂ x| ≤ |q₁ x| + |q₂ x| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  have hδc : AEStronglyMeasurable (fun x => ((δ x : ℝ) : ℂ)) (μBox3 L) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hδm
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff hS]
    exact (integrable_pot hq₁ |>.sub (integrable_pot hq₂)).ofReal
  have hf_L2 : MemLp f 2 volume := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
    exact MemLp.of_bound hδc (2 * M) hδb
  -- every Fourier coefficient vanishes
  have hδint : ∀ (c : R3 → ℝ), Continuous c →
      ∫ x, δ x * c x ∂(μBox3 L) =
        ∫ x, q₁ x * c x ∂(μBox3 L) - ∫ x, q₂ x * c x ∂(μBox3 L) := by
    intro c hc
    rw [← integral_sub (integrable_pot_mul hq₁ hc) (integrable_pot_mul hq₂ hc)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [δ]; ring
  have hF : ∀ w : R3, 𝓕 f w = 0 := by
    intro w
    set ξ : R3 := (2 * Real.pi) • w
    have hcos : ∫ x, δ x * Real.cos ⟪ξ, x⟫ ∂(μBox3 L) = 0 := by
      rw [hδint (fun x => Real.cos ⟪ξ, x⟫)
        (Real.continuous_cos.comp (continuous_const.inner continuous_id)), (hcs ξ).1,
        sub_self]
    have hsin : ∫ x, δ x * Real.sin ⟪ξ, x⟫ ∂(μBox3 L) = 0 := by
      rw [hδint (fun x => Real.sin ⟪ξ, x⟫)
        (Real.continuous_sin.comp (continuous_const.inner continuous_id)), (hcs ξ).2,
        sub_self]
    have hic : Integrable (fun x => δ x * Real.cos ⟪ξ, x⟫) (μBox3 L) := by
      have := (integrable_pot_mul hq₁ (f := fun x => Real.cos ⟪ξ, x⟫)
        (Real.continuous_cos.comp (continuous_const.inner continuous_id))).sub
        (integrable_pot_mul hq₂ (f := fun x => Real.cos ⟪ξ, x⟫)
        (Real.continuous_cos.comp (continuous_const.inner continuous_id)))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [δ, Pi.sub_apply]; ring
    have his : Integrable (fun x => δ x * Real.sin ⟪ξ, x⟫) (μBox3 L) := by
      have := (integrable_pot_mul hq₁ (f := fun x => Real.sin ⟪ξ, x⟫)
        (Real.continuous_sin.comp (continuous_const.inner continuous_id))).sub
        (integrable_pot_mul hq₂ (f := fun x => Real.sin ⟪ξ, x⟫)
        (Real.continuous_sin.comp (continuous_const.inner continuous_id)))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [δ, Pi.sub_apply]; ring
    have hpt : ∀ x : R3, Real.fourierChar (-⟪x, w⟫) • ((δ x : ℝ) : ℂ) =
        ((δ x * Real.cos ⟪ξ, x⟫ : ℝ) : ℂ) - Complex.I * ((δ x * Real.sin ⟪ξ, x⟫ : ℝ) : ℂ) := by
      intro x
      have hθ : ⟪ξ, x⟫ = 2 * Real.pi * ⟪x, w⟫ := by
        rw [real_inner_smul_left, real_inner_comm]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hθ, mul_neg, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [Real.fourier_eq]
    have hind : (fun v => Real.fourierChar (-⟪v, w⟫) • f v) =
        S.indicator fun v => Real.fourierChar (-⟪v, w⟫) • ((δ v : ℝ) : ℂ) := by
      funext v
      by_cases hv : v ∈ S
      · simp [f, hv]
      · simp [f, hv]
    rw [hind, integral_indicator hS]
    change ∫ v, Real.fourierChar (-⟪v, w⟫) • ((δ v : ℝ) : ℂ) ∂(μBox3 L) = 0
    simp_rw [hpt]
    calc ∫ v, (((δ v * Real.cos ⟪ξ, v⟫ : ℝ) : ℂ) - Complex.I * ((δ v * Real.sin ⟪ξ, v⟫ : ℝ) : ℂ))
          ∂(μBox3 L)
        = ∫ v, ((δ v * Real.cos ⟪ξ, v⟫ : ℝ) : ℂ) ∂(μBox3 L) -
            ∫ v, Complex.I * ((δ v * Real.sin ⟪ξ, v⟫ : ℝ) : ℂ) ∂(μBox3 L) :=
          integral_sub hic.ofReal (his.ofReal.const_mul Complex.I)
      _ = 0 := by
          rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hcos, hsin]
          simp
  -- Plancherel: `f = 0` a.e.
  have hae_F := fourier_ae_eq_L2_Rd (d := 3) hf_int hf_L2
  have hF_zero : (𝓕 (hf_L2.toLp f) : Lp ℂ 2 (volume : Measure R3)) = 0 := by
    apply Lp.ext
    filter_upwards [hae_F, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure R3))]
      with ξ h1 h2
    rw [← h1, hF ξ, h2, Pi.zero_apply]
  have hLp_zero : hf_L2.toLp f = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by
      change (𝓕 (hf_L2.toLp f) : Lp ℂ 2 (volume : Measure R3)) =
        (Lp.fourierTransformₗᵢ R3 ℂ) 0
      rw [map_zero]; exact hF_zero)
  have hae_f : f =ᵐ[volume] 0 := by
    have h1 := hf_L2.coeFn_toLp
    rw [hLp_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume))
  rw [Filter.EventuallyEq, ae_restrict_iff' hS]
  filter_upwards [hae_f] with x hx hxS
  have : ((δ x : ℝ) : ℂ) = 0 := by
    have := hx; simp only [f, indicator_of_mem hxS, Pi.zero_apply] at this; exact this
  have : δ x = 0 := by exact_mod_cast this
  simp only [δ] at this
  linarith

end Fourier

/-! ## Section 8: uniqueness -/

section Uniqueness

variable {L : ℝ} (hL : 0 < L) {M : ℝ}

/-- **Nonlinear Calderón uniqueness for `Δu = q u³` on `Q_L` (AH79N).** Let `q₁, q₂` be
measurable with `|qᵢ| ≤ M` a.e. on `Q_L`. If their weak DtN pairings agree,
`Λ_{q₁}(εF)(G) = Λ_{q₂}(εF)(G)`, for all `C²` weakly harmonic `F`, `G` and every `ε` for which
`εF` is admissible, then `q₁ = q₂` a.e. on `Q_L`. -/
theorem semilinear_cubic_calderon_uniqueness {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂)
    (hdtn : ∀ (h g : R3 → ℝ) (hh : IsHarm L hL h) (hg : IsHarm L hL g) (ε : ℝ),
      Admissible L M hL (ε • embH1 L hL h (hh.smooth.of_le (by norm_num))) →
      dtnCubic hL hq₁ (ε • embH1 L hL h (hh.smooth.of_le (by norm_num)))
          (embH1 L hL g (hg.smooth.of_le (by norm_num))) =
        dtnCubic hL hq₂ (ε • embH1 L hL h (hh.smooth.of_le (by norm_num)))
          (embH1 L hL g (hg.smooth.of_le (by norm_num)))) :
    q₁ =ᵐ[μBox3 L] q₂ := by
  have hcub : ∀ h g : R3 → ℝ, IsHarm L hL h → IsHarm L hL g →
      ∫ x, q₁ x * (h x * h x * (h x * g x)) ∂(μBox3 L) =
        ∫ x, q₂ x * (h x * h x * (h x * g x)) ∂(μBox3 L) := by
    intro h g hh hg
    set F := embH1 L hL h (hh.smooth.of_le (by norm_num))
    set G := embH1 L hL g (hg.smooth.of_le (by norm_num))
    have hlift : harmLift hL F = F := harmLift_embH1_of_isHarm hL hh
    have hGm : MemLp (val L G) 4 (μBox3 L) :=
      (memLp_μBox3_of_continuous L 4 hg.smooth.continuous).ae_eq (val_embH1_ae hL _).symm
    have e := integral_cubic_eq_of_dtnCubic_eq hL hq₁ hq₂ (F := F) (G := G)
      (memLp_val_harmLift_of_isHarm hL hh 4) hg.harm hGm (hdtn h g hh hg)
    rw [hlift] at e
    have hc : ∀ q : R3 → ℝ, ∫ x, q x * (val L F x * val L F x * (val L F x * val L G x))
        ∂(μBox3 L) = ∫ x, q x * (h x * h x * (h x * g x)) ∂(μBox3 L) := by
      intro q
      refine integral_congr_ae ?_
      filter_upwards [val_embH1_ae hL (hh.smooth.of_le (by norm_num)),
        val_embH1_ae hL (hg.smooth.of_le (by norm_num))] with x h1 h2
      rw [h1, h2]
    rwa [hc, hc] at e
  exact ae_eq_of_integral_cos_sin_eq hq₁ hq₂
    (integral_cos_sin_eq hL hq₁ hq₂ (fun h g hh hg => integral_mul_eq_of_cubic_eq hL hq₁ hq₂
      hcub hh hg))

/-- **Nonlinear Calderón uniqueness, all-data form.** Equal weak DtN pairings on all admissible
boundary data `F` and all `G` with value in `L⁴` force `q₁ = q₂` a.e. on `Q_L`. -/
theorem semilinear_cubic_calderon_uniqueness_all {q₁ q₂ : R3 → ℝ} (hq₁ : IsBddPot L M q₁)
    (hq₂ : IsBddPot L M q₂)
    (hdtn : ∀ F G : H1Box3 L, Admissible L M hL F → MemLp (val L G) 4 (μBox3 L) →
      dtnCubic hL hq₁ F G = dtnCubic hL hq₂ F G) :
    q₁ =ᵐ[μBox3 L] q₂ :=
  semilinear_cubic_calderon_uniqueness hL hq₁ hq₂ fun _ _ _ hg _ hA =>
    hdtn _ _ hA ((memLp_μBox3_of_continuous L 4 hg.smooth.continuous).ae_eq
      (val_embH1_ae hL _).symm)

end Uniqueness

end MathlibExt.Analysis.Scattering.SemilinearCubicCalderonInverse3D
