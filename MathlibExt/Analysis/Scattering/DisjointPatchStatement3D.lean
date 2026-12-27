/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

open MeasureTheory Metric
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

/-- The trace of `u ∈ H¹(B)` vanishes on `∂B \ Γ`: near every sphere point outside `Γ`, the zero
extension of `u` (with the zero extension of `G`) is a weak gradient pair. -/
def TraceVanishOff (Γ : Set R3) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  ∀ p ∈ sphere (0 : R3) 1, p ∉ Γ → ∃ r > 0, ∀ φ, IsTest φ → tsupport φ ⊆ ball p r → ∀ j,
    ∫ x, (ball (0 : R3) 1).indicator u x * pd j φ x = -∫ x, (ball (0 : R3) 1).indicator (G j) x * φ x

/-- Patch data error: sources with trace in `Γs`, receivers (test traces) in `Γr`. Weaker than
`MagDataErrLe` (fewer `u₁`, fewer `w`), so a theorem from it is stronger. `Γs ∩ Γr = ∅` allowed. -/
def MagPatchDataErrLe (Γs Γr : Set R3) (P₁ P₂ : MagPot) (δ : ℝ) : Prop :=
  ∀ u₁ G₁, IsMagSolB P₁ u₁ G₁ → TraceVanishOff Γs u₁ G₁ → ∃ v₂ G₂, IsMagSolB P₂ v₂ G₂ ∧
    SameTraceB u₁ G₁ v₂ G₂ ∧ ∀ w Gw, IsH1B w Gw → TraceVanishOff Γr w Gw →
      ‖magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw‖ ≤ δ * h1NormB u₁ G₁ * h1NormB w Gw

/-- Uniform Dirichlet bound with constant `K` for `P` (the hypothesis the patch reduction adds). -/
def DirichletBoundLe (K : ℝ) (P : MagPot) : Prop :=
  ∀ z Gz, IsH10B z Gz → ∀ η : ℝ, 0 ≤ η → (∀ w Gw, IsH10B w Gw → ‖magForm P z Gz w Gw‖ ≤ η * h1NormB w Gw) →
    h1NormB z Gz ≤ K * η

/-- The zero potential. -/
def zeroPot : MagPot := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem eLpNorm_eq_restrict_of_zero_off {f : R3 → ℂ}
    (h0 : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → f x = 0) :
    eLpNorm f 2 volume = eLpNorm f 2 μB := by
  have : f =ᵐ[volume] (ball (0 : R3) 1).indicator f := by
    filter_upwards [h0] with x hx
    by_cases hb : x ∈ ball (0 : R3) 1
    · simp [hb]
    · simp [hb, hx hb]
  rw [eLpNorm_congr_ae this, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]

theorem toReal_eLpNorm_sq_μB {f : R3 → ℂ} (hf : MemLp f 2 μB) :
    (eLpNorm f 2 μB).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μB := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
  norm_num

/-- `magForm 0 z G z̄ Ḡ = Σⱼ ∫_B |Gⱼ|²`. -/
theorem magForm_zeroPot_conj (z : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (hG : ∀ j, MemLp (G j) 2 μB) :
    magForm zeroPot z G (fun x => conj (z x)) (fun j x => conj (G j x)) =
      ((∑ j, (eLpNorm (G j) 2 μB).toReal ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ x, magIntegrand zeroPot z G (fun x => conj (z x)) (fun j x => conj (G j x)) x =
      ∑ j, ((‖G j x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [magIntegrand, zeroPot, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      sub_zero, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint : ∀ j, Integrable (fun x => ((‖G j x‖ ^ 2 : ℝ) : ℂ)) μB := fun j =>
    ((hG j).integrable_norm_rpow (by norm_num) (by norm_num)).ofReal.congr
      (ae_of_all _ fun x => by simp)
  rw [magForm, integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun j _ => hint j]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_complex_ofReal, toReal_eLpNorm_sq_μB (hG j)]

theorem h1NormB_conj {z : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hz : MemLp z 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) :
    h1NormB (fun x => conj (z x)) (fun j x => conj (G j x)) = h1NormB z G := by
  have e : ∀ {f : R3 → ℂ}, MemLp f 2 μB → eLpNorm (fun x => conj (f x)) 2 μB = eLpNorm f 2 μB :=
    fun hf => eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      hf.aestronglyMeasurable (ae_of_all _ fun x => Complex.norm_conj _)
  simp only [h1NormB, e hz, e (hG _)]

/-- **Non-vacuity of the K hypothesis**: the zero potential satisfies the uniform Dirichlet bound. -/
theorem exists_dirichletBoundLe_zeroPot : ∃ K : ℝ, 0 < K ∧ DirichletBoundLe K zeroPot := by
  obtain ⟨Kp, hKp, hP⟩ := exists_eLpNorm_two_le_weak
  refine ⟨3 * Kp.toReal ^ 2 + 1, by positivity, fun z Gz hz η hη0 hη => ?_⟩
  have hz6 := hz
  obtain ⟨h2, -, hG2, hw, h0⟩ := hz
  have hGB : ∀ j, MemLp (Gz j) 2 μB := fun j => (hG2 j).restrict _
  have hzB : MemLp z 2 μB := h2.restrict _
  set a : ℝ := ∑ j, (eLpNorm (Gz j) 2 μB).toReal ^ 2 with ha
  set N := h1NormB z Gz with hN
  have hN0 : 0 ≤ N := h1NormB_nonneg _ _
  -- the form tested with the conjugate
  have hform := hη _ _ hz6.conj
  rw [magForm_zeroPot_conj z Gz hGB, Complex.norm_real, Real.norm_eq_abs, h1NormB_conj hzB hGB] at hform
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun j _ => by positivity
  rw [abs_of_nonneg ha0] at hform
  -- Poincaré
  have hG0 : ∀ j, ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → Gz j x = 0 :=
    gradient_zero_off_ball h2 hG2 hw h0
  have hb := hP h2 hG2 hw h0
  rw [eLpNorm_eq_restrict_of_zero_off h0] at hb
  simp_rw [eLpNorm_eq_restrict_of_zero_off (hG0 _)] at hb
  have hfin : ∀ j, eLpNorm (Gz j) 2 μB ≠ ⊤ := fun j => (hGB j).eLpNorm_ne_top
  have hr : (eLpNorm z 2 μB).toReal ≤ Kp.toReal * ∑ j, (eLpNorm (Gz j) 2 μB).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => hfin j, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKp (ENNReal.sum_ne_top.2 fun j _ => hfin j)) hb
  have hz2 : (eLpNorm z 2 μB).toReal ^ 2 ≤ 3 * Kp.toReal ^ 2 * a := by
    calc (eLpNorm z 2 μB).toReal ^ 2
        ≤ (Kp.toReal * ∑ j, (eLpNorm (Gz j) 2 μB).toReal) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
      _ = Kp.toReal ^ 2 * (∑ j, (eLpNorm (Gz j) 2 μB).toReal) ^ 2 := by ring
      _ ≤ Kp.toReal ^ 2 * (3 * a) :=
          mul_le_mul_of_nonneg_left (UnboundedMagneticExampleLM3D.sum_sq_le_three _) (by positivity)
      _ = _ := by ring
  have hNsq : N ^ 2 = (eLpNorm z 2 μB).toReal ^ 2 + a := by
    rw [hN, h1NormB, Real.sq_sqrt (by positivity)]
  have key : N ^ 2 ≤ (3 * Kp.toReal ^ 2 + 1) * η * N := by
    rw [hNsq]; nlinarith [hform]
  rcases hN0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith [key]

/-- **Disjoint source/receiver patches** (statement, D0 frozen 2026-12-27): Theorem A from patch data,
**assuming the Dirichlet problem is uniformly solvable over the class with bound `K`** (`DirichletBoundLe K`),
an explicit hypothesis that Theorem A does not need. A corollary of `UnboundedMagStabThmA` by the
known-collar reduction (`A = 0`, `q = 0` on `1/2 < |x| < 1`). Not proved here. -/
def UnboundedMagPatchStab : Prop :=
  ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ Os Or : Set R3, IsOpen Os → IsOpen Or → (Os ∩ sphere (0 : R3) 1).Nonempty →
    (Or ∩ sphere (0 : R3) 1).Nonempty →
  ∀ t M K : ℝ, 0 < t → t < 1 → 1 ≤ M → 0 < K → ∃ C δ₀ θ₁ θ₂ : ℝ,
    0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
    ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      DirichletBoundLe K P₁ → DirichletBoundLe K P₂ →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → MagPatchDataErrLe (Os ∩ sphere 0 1) (Or ∩ sphere 0 1) P₁ P₂ δ →
      curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₁)) ∧
        qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₂))

/-- Sanity: full data give patch data, so the patch hypothesis is weaker. -/
theorem MagDataErrLe.patch {P₁ P₂ : MagPot} {δ : ℝ} (h : MagDataErrLe P₁ P₂ δ) (Γs Γr : Set R3) :
    MagPatchDataErrLe Γs Γr P₁ P₂ δ := fun u₁ G₁ hu _ => by
  obtain ⟨v₂, G₂, hv, htr, hb⟩ := h u₁ G₁ hu
  exact ⟨v₂, G₂, hv, htr, fun w Gw hw _ => hb w Gw hw⟩


/-! ## v2 (2026-12-27): the Dirichlet problem is assumed SOLVABLE, not only a priori bounded

Why v2: `MagDataErrLe` asks for a `P₂`-solution with the trace of EVERY `P₁`-solution, and the
sources pass needs solutions of the transposed problems (`MagPot.negA`). The class gives only
uniqueness ((H0)); getting existence from it is the Fredholm alternative, not in the library. So
v2 assumes existence plus the bound `K` (`DirichletSolvLe`) for `P₁`, `P₂` and their transposes.
**Solvability over the class is assumed, not proved.** The v1 statement is kept above unchanged. -/

/-- **Uniform solvability of the Dirichlet problem with bound `K`**: the a priori bound
`DirichletBoundLe K P`, and for every `u ∈ H¹(B)` some `y ∈ H¹₀(B)` with `Q_P(y, ·) = Q_P(u, ·)` on
`H¹₀(B)` (so `u - y` is a `P`-solution with the trace of `u`). An ASSUMPTION of the v2 statement. -/
def DirichletSolvLe (K : ℝ) (P : MagPot) : Prop :=
  DirichletBoundLe K P ∧ ∀ u Gu, IsH1B u Gu → ∃ y Gy, IsH10B y Gy ∧
    ∀ w Gw, IsH10B w Gw → magForm P y Gy w Gw = magForm P u Gu w Gw

theorem isSmallPot_zeroPot : UnboundedMagneticExampleLM3D.IsSmallPot 0 zeroPot := by
  refine ⟨fun _ => measurable_const, measurable_const, fun _ => measurable_const, ?_, ?_, ?_⟩ <;>
    simp [zeroPot]

theorem zeroPot_negA : zeroPot.negA = zeroPot := by
  simp only [MagPot.negA, zeroPot, neg_zero]

/-- `Q₀(u, w) = Σⱼ ∫_B Gᵤⱼ Gwⱼ`. -/
theorem magForm_zeroPot_eq (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (hGu : ∀ j, MemLp (Gu j) 2 μB)
    (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    magForm zeroPot u Gu w Gw = ∑ j, ∫ x, Gu j x * Gw j x ∂μB := by
  have hpt : ∀ x, magIntegrand zeroPot u Gu w Gw x = ∑ j, Gu j x * Gw j x := fun x => by
    simp only [magIntegrand, zeroPot, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      sub_zero, Finset.sum_const_zero]
  rw [magForm, integral_congr_ae (ae_of_all _ hpt)]
  exact integral_finsetSum _ fun j _ => (hGu j).integrable_mul (hGw j)

/-- **Non-vacuity of the v2 hypothesis**: the zero potential and its transpose are uniformly
solvable (Lax–Milgram, `exists_h10_solve`, with the a priori bound of v1). -/
theorem exists_dirichletSolvLe_zeroPot :
    ∃ K : ℝ, 0 < K ∧ DirichletSolvLe K zeroPot ∧ DirichletSolvLe K zeroPot.negA := by
  obtain ⟨K, hK, hb⟩ := exists_dirichletBoundLe_zeroPot
  obtain ⟨KP, hKP, hPo⟩ := UnboundedMagneticExampleLM3D.exists_poincare_sq
  have hs : DirichletSolvLe K zeroPot := by
    refine ⟨hb, fun u Gu hu => ?_⟩
    have hGu : ∀ j, MemLp (Gu j) 2 μB := hu.1.2.1
    have hF : ∀ j, MemLp ((ball (0 : R3) 1).indicator (Gu j)) 2 volume := fun j =>
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (hGu j)
    obtain ⟨y, Gy, hy, hyeq, -⟩ := UnboundedMagneticExampleLM3D.exists_h10_solve le_rfl
      isSmallPot_zeroPot hKP hPo (by norm_num) (MemLp.zero : MemLp (0 : R3 → ℂ) 2 volume) hF
    refine ⟨y, Gy, hy, fun w Gw hw => ?_⟩
    have hGw : ∀ j, MemLp (Gw j) 2 μB := fun j => (hw.2.2.1 j).restrict _
    rw [hyeq w Gw hw, magForm_zeroPot_eq u Gu hGu w Gw hGw, UnboundedMagneticExampleLM3D.rhsC']
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext x
    by_cases hx : x ∈ ball (0 : R3) 1 <;> simp [hx]
  exact ⟨K, hK, hs, by rw [zeroPot_negA]; exact hs⟩

/-- **Disjoint source/receiver patches, v2 statement** (2026-12-27). As `UnboundedMagPatchStab`, but
**assuming the Dirichlet problem is uniformly solvable over the class with bound `K`**, for both
potentials and their transposes (`DirichletSolvLe K` for `P₁`, `P₂`, `P₁.negA`, `P₂.negA`): an explicit
hypothesis that Theorem A does not need, assumed here and not proved. A corollary of
`UnboundedMagStabThmA` by the known-collar reduction (`A = 0`, `q = 0` on `3/4 < |x| < 1`). -/
def UnboundedMagPatchStabV2 : Prop :=
  ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ Os Or : Set R3, IsOpen Os → IsOpen Or → (Os ∩ sphere (0 : R3) 1).Nonempty →
    (Or ∩ sphere (0 : R3) 1).Nonempty →
  ∀ t M K : ℝ, 0 < t → t < 1 → 1 ≤ M → 0 < K → ∃ C δ₀ θ₁ θ₂ : ℝ,
    0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
    ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      DirichletSolvLe K P₁ → DirichletSolvLe K P₂ →
      DirichletSolvLe K P₁.negA → DirichletSolvLe K P₂.negA →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → MagPatchDataErrLe (Os ∩ sphere 0 1) (Or ∩ sphere 0 1) P₁ P₂ δ →
      curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₁)) ∧
        qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₂))

#print axioms exists_dirichletBoundLe_zeroPot
#print axioms MagDataErrLe.patch
#print axioms exists_dirichletSolvLe_zeroPot
end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
end
