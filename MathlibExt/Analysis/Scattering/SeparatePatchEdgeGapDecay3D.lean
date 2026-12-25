/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D
public import MathlibExt.Analysis.Scattering.SeparatePatchLogLogStability3D

/-!
# Decaying edge gaps: rung SS4 closed, and the log-log headline with no named input

Rung SS4e, part 3, of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
`edge_gap_core` bounds the scale-`t` edge gap by an a priori constant `KD(t)` and, for small SS3
data, by the cone-chain bound. Here

* every `t`-dependent constant is bounded by `C t^{-n}` on `(0, 1]` (`PolyBd`);
* the cone-chain bound is `≤ Q(t) ε^{κ t^μ}` with `μ = depthExponent` (`edgeBound_le`);
* for large data the a priori bound is used, since then `ε` is bounded below;

which proves `EdgeGapDecay`, the one input of `loglog_stability_of_edgeGapDecay`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

variable {L z ρ : ℝ}

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
open MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
open MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)
open MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D (nearN)
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D
open MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D
open MathlibExt.Analysis.Scattering.ShrinkingBallChain3D

/-! ## Polynomial bounds in `1/t` -/

/-- `|f t| ≤ C t^{-n}` on `(0, 1]`. -/
def PolyBd (f : ℝ → ℝ) : Prop :=
  ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → |f t| ≤ C * t ^ (-n)

theorem rpow_neg_mono {t n m : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hnm : n ≤ m) :
    t ^ (-n) ≤ t ^ (-m) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)

theorem polyBd_const (c : ℝ) : PolyBd fun _ => c :=
  ⟨|c|, 0, abs_nonneg _, le_rfl, fun t ht _ => by rw [neg_zero, Real.rpow_zero, mul_one]⟩

theorem polyBd_inv : PolyBd fun t => t⁻¹ :=
  ⟨1, 1, zero_le_one, zero_le_one, fun t ht _ => by
    rw [abs_of_pos (inv_pos.2 ht), one_mul, Real.rpow_neg_one]⟩

theorem polyBd_of_abs_le {f g : ℝ → ℝ} (hf : PolyBd f)
    (h : ∀ t, 0 < t → t ≤ 1 → |g t| ≤ |f t|) : PolyBd g := by
  obtain ⟨C, n, hC, hn, hb⟩ := hf
  exact ⟨C, n, hC, hn, fun t ht ht1 => (h t ht ht1).trans (hb t ht ht1)⟩

theorem polyBd_congr {f g : ℝ → ℝ} (hf : PolyBd f) (h : ∀ t, 0 < t → t ≤ 1 → g t = f t) :
    PolyBd g := polyBd_of_abs_le hf fun t ht ht1 => by rw [h t ht ht1]

theorem polyBd_mul {f g : ℝ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun t => f t * g t := by
  obtain ⟨C₁, n₁, hC₁, hn₁, h₁⟩ := hf
  obtain ⟨C₂, n₂, hC₂, hn₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, n₁ + n₂, mul_nonneg hC₁ hC₂, add_nonneg hn₁ hn₂, fun t ht ht1 => ?_⟩
  rw [abs_mul, neg_add, Real.rpow_add ht]
  calc |f t| * |g t| ≤ (C₁ * t ^ (-n₁)) * (C₂ * t ^ (-n₂)) :=
        mul_le_mul (h₁ t ht ht1) (h₂ t ht ht1) (abs_nonneg _) ((abs_nonneg _).trans (h₁ t ht ht1))
    _ = _ := by ring

theorem polyBd_add {f g : ℝ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun t => f t + g t := by
  obtain ⟨C₁, n₁, hC₁, hn₁, h₁⟩ := hf
  obtain ⟨C₂, n₂, hC₂, hn₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max n₁ n₂, add_nonneg hC₁ hC₂, hn₁.trans (le_max_left _ _), fun t ht ht1 => ?_⟩
  have e₁ := rpow_neg_mono ht ht1 (le_max_left n₁ n₂)
  have e₂ := rpow_neg_mono ht ht1 (le_max_right n₁ n₂)
  calc |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ C₁ * t ^ (-n₁) + C₂ * t ^ (-n₂) := add_le_add (h₁ t ht ht1) (h₂ t ht ht1)
    _ ≤ C₁ * t ^ (-max n₁ n₂) + C₂ * t ^ (-max n₁ n₂) := by gcongr
    _ = _ := by ring

theorem polyBd_pow {f : ℝ → ℝ} (hf : PolyBd f) (k : ℕ) : PolyBd fun t => f t ^ k := by
  induction k with
  | zero => simpa using polyBd_const 1
  | succ k ih => exact polyBd_congr (polyBd_mul ih hf) fun t _ _ => pow_succ _ _

theorem polyBd_max {f g : ℝ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun t => max (f t) (g t) :=
  polyBd_of_abs_le (polyBd_add (polyBd_of_abs_le hf fun t _ _ => (abs_abs _).le)
      (polyBd_of_abs_le hg fun t _ _ => (abs_abs _).le)) fun t _ _ => by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (f t)) (abs_nonneg (g t)))]
    exact (abs_max_le_max_abs_abs).trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))

theorem polyBd_sqrt {f : ℝ → ℝ} (hf : PolyBd f) : PolyBd fun t => Real.sqrt (f t) := by
  obtain ⟨C, n, hC, hn, h⟩ := hf
  refine ⟨Real.sqrt C, n / 2, Real.sqrt_nonneg _, by positivity, fun t ht ht1 => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (f t) ≤ Real.sqrt (C * t ^ (-n)) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (h t ht ht1))
    _ = Real.sqrt C * t ^ (-(n / 2)) := by
        rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (t ^ (-n)), ← Real.rpow_mul ht.le]
        ring_nf

theorem polyBd_id : PolyBd fun t => t :=
  ⟨1, 0, zero_le_one, le_rfl, fun t ht ht1 => by
    rw [neg_zero, Real.rpow_zero, mul_one, abs_of_pos ht]; exact ht1⟩

theorem PolyBd.exists_le {f : ℝ → ℝ} (hf : PolyBd f) :
    ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ C * t ^ (-n) := by
  obtain ⟨C, n, hC, hn, h⟩ := hf
  exact ⟨C, n, hC, hn, fun t ht ht1 => (le_abs_self _).trans (h t ht ht1)⟩

/-! ## Norms of the edge tests -/

/-- The bound for `|χ_N|, |χ_N'|`. -/
def chiM (L σ : ℝ) : ℝ := max 1 (stepSlope / (L / 2 - (σ + L / 2) / 2))

/-- The `H¹` bound of the output test with bump radius `r`. -/
def bfB (L σ r : ℝ) : ℝ := Real.sqrt (L ^ 3 * ((chiM L σ * (r⁻¹ * r⁻¹)) ^ 2 +
  3 * (chiM L σ * (r⁻¹ * (r⁻¹ + unitBumpSlope * (r⁻¹) ^ 2))) ^ 2))

theorem boxNorm_sepOut_bump_le {L σ r c₁ c₂ : ℝ} (hL : 0 < L) (hσL : σ < L / 2) (hr : 0 < r)
    (pf : ContDiff ℝ 1 (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 0 true).symm)) :
    boxNorm L (embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 0 true).symm) pf) ≤ bfB L σ r := by
  have e : (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 0 true).symm) =
      fun p : R3 => chiN L σ (p 0) * bumpTest r c₁ (p 1) * bumpTest r c₂ (p 2) :=
    funext fun x => sepOut_apply _ _ _ x
  have key : ∀ (g₁ g₂ : R3 → ℝ) (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂), g₁ = g₂ →
      boxNorm L (embH1 L hL g₁ h₁) = boxNorm L (embH1 L hL g₂ h₂) := by
    rintro _ _ _ _ rfl; rfl
  have pf' : ContDiff ℝ 1 (fun p : R3 => chiN L σ (p 0) * bumpTest r c₁ (p 1) *
      bumpTest r c₂ (p 2)) := e ▸ pf
  rw [key _ _ pf pf' e, AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm,
    ← Real.sqrt_sq (norm_nonneg _)]
  have h := norm_embH1_bumpTest_sq_le hL ((contDiff_chiN L σ).of_le (by simp))
    (Mχ := chiM L σ) (fun t => (AdjacentFaceStability3D.abs_chiN_le L σ t).trans (le_max_left _ _))
    (fun t => (AdjacentFaceStability3D.abs_deriv_chiN_le hσL t).trans (le_max_right _ _)) abs_deriv_unitBump_le hr c₁ c₂ pf'
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  unfold bfB
  congr 1
  rw [div_eq_mul_inv, inv_pow]

theorem norm_h1ValLp_embH1_le {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) : ‖h1ValLp L (embH1 L hL u hu)‖ ≤ Real.sqrt (L ^ 3) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfin : volume (boxSetND b3 L) ≠ ⊤ := by
    rw [volume_boxSetND_b3_slab hL]; exact ENNReal.ofReal_ne_top
  have hsq : ∀ x, (u x) ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have hiu : IntegrableOn (fun x => (u x) ^ 2) (boxSetND b3 L) :=
    (integrableOn_const hfin (C := M ^ 2)).mono' (hu.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq x)
  have hI : h1ValNormSq L (embH1 L hL u hu) ≤ L ^ 3 * M ^ 2 := by
    rw [h1ValNormSq_embH1 hL hu]
    calc ∫ x in boxSetND b3 L, (u x) ^ 2 ≤ ∫ _x in boxSetND b3 L, M ^ 2 :=
          setIntegral_mono_on hiu (integrableOn_const hfin) (measurableSet_boxSetND b3 L)
            fun x _ => hsq x
      _ = L ^ 3 * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND_b3_slab hL,
            ENNReal.toReal_ofReal (by positivity)]
  rw [← sqrt_h1ValNormSq, ← Real.sqrt_sq hM0, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hI

theorem norm_h1ValLp_sepIn_thin_le {L β r c₁ c₂ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (pf : ContDiff ℝ 1 (sepTest (thinP L β) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 1 true).symm)) :
    ‖h1ValLp L (embH1 L hL (sepTest (thinP L β) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 1 true).symm) pf)‖ ≤ Real.sqrt (L ^ 3) * (r⁻¹ * r⁻¹) := by
  refine norm_h1ValLp_embH1_le hL pf fun x => ?_
  rw [sepIn_apply, abs_mul, abs_mul]
  have hb : ∀ y t, |bumpTest r y t| ≤ r⁻¹ := fun y t => by
    rw [abs_of_nonneg (bumpTest_nonneg hr y t)]; exact bumpTest_le hr y t
  have h1 : |thinP L β (x 1)| ≤ 1 := by
    unfold thinP; rw [abs_of_nonneg (band_nonneg _ _ _ _)]; exact band_le_one _ _ _ _
  calc |thinP L β (x 1)| * |bumpTest r c₁ (x 0)| * |bumpTest r c₂ (x 2)| ≤ 1 * r⁻¹ * r⁻¹ := by
        gcongr
        · exact hb _ _
        · exact hb _ _
    _ = r⁻¹ * r⁻¹ := by ring

/-! ## The swapped patch tests vanish off `V_D` -/

theorem patch_vanishes {L u δD r' : ℝ} {V_D : Set R3} {qD : R3} {y₀ : ℝ × ℝ}
    (hδD : 0 < δD) (hball : ball qD δD ⊆ V_D) (hqD1 : qD 1 = L / 2) (hr' : 0 < r')
    (hr'u : r' ≤ u / 8) (hy1 : |y₀.1 - qD 0| ≤ u / 2) (hy2 : |y₀.2 - qD 2| ≤ u / 2)
    (huδ : u ≤ δD / 4) (hq0 : |qD 0| + u < L / 2) (hq2 : |qD 2| + u < L / 2) :
    VanishesOffPatch L V_D (patchTest L 0 y₀ r' ∘ swap01) := by
  intro x hxb hxe hxV
  have e : (patchTest L 0 y₀ r' ∘ swap01) x =
      patchCutoff L 0 (x 1) * bumpTest r' y₀.1 (x 0) * bumpTest r' y₀.2 (x 2) := by
    simp only [Function.comp_apply, patchTest, swap01_apply]
    rfl
  rw [e]
  by_contra hne
  have hA : bumpTest r' y₀.1 (x 0) ≠ 0 := fun h => hne (by rw [h]; ring)
  have hB : bumpTest r' y₀.2 (x 2) ≠ 0 := fun h => hne (by rw [h]; ring)
  have hC : patchCutoff L 0 (x 1) ≠ 0 := fun h => hne (by rw [h]; ring)
  have h0 := abs_lt.1 (bumpTest_ne_zero_imp hr' hA)
  have h2 := abs_lt.1 (bumpTest_ne_zero_imp hr' hB)
  have hy1' := abs_le.1 hy1
  have hy2' := abs_le.1 hy2
  have hq0' := abs_lt.1 (show |qD 0| < L / 2 - u by linarith)
  have hq2' := abs_lt.1 (show |qD 2| < L / 2 - u by linarith)
  have hx1 : L / 4 < x 1 := by
    by_contra h
    exact hC (patchCutoff_eq_zero (by linarith) (by linarith))
  have hx1' : x 1 = L / 2 := by
    obtain ⟨i, hi⟩ := hxe
    have hb1 := abs_le.1 (hxb 1)
    fin_cases i
    · exact absurd hi (ne_of_lt (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩))
    · rcases (abs_eq (by linarith)).1 hi with h | h
      · exact h
      · simp at h; linarith
    · exact absurd hi (ne_of_lt (abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩))
  refine hxV (hball ?_)
  rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, hx1', hqD1, sub_self, abs_zero]
  rw [Real.sqrt_lt' hδD]
  have a0 : |x 0 - qD 0| < 5 * u / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have a2 : |x 2 - qD 2| < 5 * u / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have s0 := pow_lt_pow_left₀ a0 (abs_nonneg _) two_ne_zero
  have s2 := pow_lt_pow_left₀ a2 (abs_nonneg _) two_ne_zero
  have hu0 : 0 < u := by linarith
  nlinarith

/-! ## The cone-chain bound as a power of `ε` -/

/-- The `ε`-free factor of the cone-chain bound. -/
def edgeB0 (L u K₃ : ℝ) (N : ℕ) : ℝ :=
  max 1 (s4C1 L 0 u / ((3 / 5 * (u / 16)) ^ 3 * unitVol) * K₃ ^ s4θ u) ^ (chainExponent ^ N)

theorem edgeBound_le {L u KD K₃ θ₃ ε a : ℝ} {N : ℕ} (hu : 0 < u) (hKD : 1 ≤ KD) (hK₃ : 0 < K₃)
    (hε : 0 < ε) (ha : 0 < a) (hau : a ≤ u / 16) :
    edgeBound a (coneM KD (u / 16)) (s4C L 0 u KD * (K₃ * ε ^ θ₃) ^ s4θ u) N u ≤
      ((a / 5) ^ 3 * radInt)⁻¹ * Real.sqrt ((a / 5) ^ 3 * unitVol *
        (coneM KD (u / 16) * edgeB0 L u K₃ N)) *
        ε ^ (θ₃ * s4θ u * (chainExponent ^ N * (a / (u / 16)) ^ depthExponent) / 2) := by
  have hV := unitVol_pos
  have hR := radInt_pos
  have hs := s4θ_pos hu
  have hce := chainExponent_mem
  have hde := depthExponent_pos
  set s := s4θ u with hsdef
  set V := (3 / 5 * (u / 16)) ^ 3 * unitVol with hVdef
  have hV0 : 0 < V := by positivity
  set E := chainExponent ^ N * (a / (u / 16)) ^ depthExponent with hEdef
  have hq0 : 0 ≤ (a / (u / 16)) ^ depthExponent := Real.rpow_nonneg (by positivity) _
  have hq1 : (a / (u / 16)) ^ depthExponent ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 hau) hde.le
  have hcN : 0 < chainExponent ^ N := pow_pos hce.1 N
  have hE0 : 0 ≤ E := mul_nonneg hcN.le hq0
  have hE1 : E ≤ chainExponent ^ N := mul_le_of_le_one_right hcN.le hq1
  set b := s4C1 L 0 u / V * K₃ ^ s with hbdef
  have hb0 : 0 ≤ b := by have := s4C1_nonneg (L := L) (R₀' := 0) hu; positivity
  have hM : coneM KD (u / 16) = KD ^ 2 * V := rfl
  have hKD0 : 0 < KD := by linarith
  have hratio : s4C L 0 u KD * (K₃ * ε ^ θ₃) ^ s / coneM KD (u / 16) = b * ε ^ (θ₃ * s) := by
    rw [s4C_eq_of_one_le hKD, hM, Real.mul_rpow hK₃.le (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hε.le, hbdef]
    field_simp
  have hpow : (b * ε ^ (θ₃ * s)) ^ E ≤ edgeB0 L u K₃ N * ε ^ (θ₃ * s * E) := by
    rw [Real.mul_rpow hb0 (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _)
    calc b ^ E ≤ (max 1 b) ^ E := Real.rpow_le_rpow hb0 (le_max_right _ _) hE0
      _ ≤ (max 1 b) ^ (chainExponent ^ N) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hE1
  have hB0 : 0 ≤ edgeB0 L u K₃ N := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  unfold edgeBound
  rw [hratio]
  have hc : 0 ≤ (a / 5) ^ 3 * unitVol := by positivity
  have hMc : 0 ≤ coneM KD (u / 16) := by rw [hM]; positivity
  calc ((a / 5) ^ 3 * radInt)⁻¹ * Real.sqrt ((a / 5) ^ 3 * unitVol *
        (coneM KD (u / 16) * (b * ε ^ (θ₃ * s)) ^ E))
      ≤ ((a / 5) ^ 3 * radInt)⁻¹ * Real.sqrt ((a / 5) ^ 3 * unitVol *
        (coneM KD (u / 16) * edgeB0 L u K₃ N) * ε ^ (θ₃ * s * E)) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        rw [mul_assoc ((a / 5) ^ 3 * unitVol) (coneM KD (u / 16) * edgeB0 L u K₃ N)]
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact (mul_le_mul_of_nonneg_left hpow hMc).trans_eq (by ring)
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ε ^ (θ₃ * s * E)),
          ← Real.rpow_mul hε.le, mul_assoc]
        ring_nf

end MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D
