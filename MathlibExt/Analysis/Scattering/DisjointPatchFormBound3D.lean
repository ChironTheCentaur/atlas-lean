/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

/-! # D3a (checked 12-27, standard axioms): the form bound for unbounded potentials (disjoint-patch line)

`Q_P(u, w) - Q_0(u, w)` (the potential part of the magnetic form) is bounded by
`C (a + a²) ‖u‖_{H¹(B)} ‖w‖_{H¹(B)}` for `u ∈ H¹(B)`, `w ∈ H¹₀(B)`, whenever the potentials are in
`L³` with norms `≤ a` and vanish off `B̄(3/4)` (`PotL3Le a P`). `C` is universal.

`IsH1B` carries `u ∈ L⁶(B)` only qualitatively, so `u` is replaced by `m u ∈ H¹₀(B)` (`m` a smooth
cut-off equal to `1` on `B̄(4/5)`) where the potentials live, and the `H¹₀` Sobolev bound
`exists_eLpNorm_six_le_weak` is applied to `m u` and to `w`. -/
set_option autoImplicit false
@[expose] public noncomputable section
namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Metric Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

/-- The zero potential (as in the frozen D0 file). -/
def zeroPotF : MagPot := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- Potentials in `L³`, vanishing off `B̄(3/4)`, with total `L³` norm `≤ a`. -/
def PotL3Le (a : ℝ) (P : MagPot) : Prop :=
  (∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 volume) ∧ MemLp P.g0 3 volume ∧
  (∀ j, MemLp (P.g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) →
    (∀ j, P.A j x = 0) ∧ P.g0 x = 0 ∧ ∀ j, P.g j x = 0) ∧
  (∀ j, eLpNorm (fun x => (P.A j x : ℂ)) 3 volume ≤ ENNReal.ofReal a) ∧
  eLpNorm P.g0 3 volume ≤ ENNReal.ofReal a ∧ ∀ j, eLpNorm (P.g j) 3 volume ≤ ENNReal.ofReal a

/-- The potential part of the integrand as a function of the value `v` of `u`. -/
def potPart (A : Fin 3 → ℝ) (g0 : ℂ) (g : Fin 3 → ℂ) (v w : ℂ) (G Gw : Fin 3 → ℂ) : ℂ :=
  ((∑ j, (G j + Complex.I * (A j : ℂ) * v) * (Gw j - Complex.I * (A j : ℂ) * w)) +
    g0 * v * w - ∑ j, g j * (G j * w + v * Gw j)) - ∑ j, G j * Gw j

theorem magIntegrand_sub_zero (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P u G w Gw x - magIntegrand zeroPotF u G w Gw x =
      potPart (fun j => P.A j x) (P.g0 x) (fun j => P.g j x) (u x) (w x) (fun j => G j x)
        (fun j => Gw j x) := by
  simp [magIntegrand, zeroPotF, potPart]

theorem potPart_zero (v v' w : ℂ) (G Gw : Fin 3 → ℂ) :
    potPart (fun _ => 0) 0 (fun _ => 0) v w G Gw = potPart (fun _ => 0) 0 (fun _ => 0) v' w G Gw := by
  simp [potPart]

/-- Pointwise bound of the potential part. -/
theorem enorm_potPart_le (A : Fin 3 → ℝ) (g0 : ℂ) (g : Fin 3 → ℂ) (v w : ℂ) (G Gw : Fin 3 → ℂ) :
    ‖potPart A g0 g v w G Gw‖ₑ ≤
      (∑ j, ‖(A j : ℂ)‖ₑ * ‖w‖ₑ * ‖G j‖ₑ) + (∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ) +
      (∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖(A j : ℂ) * w‖ₑ) + ‖g0‖ₑ * ‖v‖ₑ * ‖w‖ₑ +
      (∑ j, ‖g j‖ₑ * ‖w‖ₑ * ‖G j‖ₑ) + ∑ j, ‖g j‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ := by
  have e : potPart A g0 g v w G Gw =
      (∑ j, (-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
        (A j : ℂ) * (A j : ℂ) * v * w)) + g0 * v * w -
        ((∑ j, g j * w * G j) + ∑ j, g j * v * Gw j) := by
    unfold potPart
    rw [← Finset.sum_add_distrib]
    have : ∀ j, (G j + Complex.I * (A j : ℂ) * v) * (Gw j - Complex.I * (A j : ℂ) * w) =
        G j * Gw j + (-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
          (A j : ℂ) * (A j : ℂ) * v * w) := fun j => by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [this, Finset.sum_add_distrib]
    have h2 : ∀ j, g j * (G j * w + v * Gw j) = g j * w * G j + g j * v * Gw j := fun j => by ring
    simp only [h2, Finset.sum_add_distrib]
    ring
  rw [e]
  refine (eNorm_sub_le).trans ?_
  have hI : ‖Complex.I‖ₑ = 1 := by rw [enorm_eq_nnnorm, Complex.nnnorm_I, ENNReal.coe_one]
  have s1 := eNorm_sum_le (Finset.univ : Finset (Fin 3)) (fun j =>
    -(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
      (A j : ℂ) * (A j : ℂ) * v * w)
  have s2 := eNorm_sum_le (Finset.univ : Finset (Fin 3)) (fun j => g j * w * G j)
  have s3 := eNorm_sum_le (Finset.univ : Finset (Fin 3)) (fun j => g j * v * Gw j)
  have t : ∀ j, ‖-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
      (A j : ℂ) * (A j : ℂ) * v * w‖ₑ ≤
      ‖(A j : ℂ)‖ₑ * ‖w‖ₑ * ‖G j‖ₑ + ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ +
        ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖(A j : ℂ) * w‖ₑ := fun j => by
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [eNorm_neg, eNorm_mul, hI, one_mul, eNorm_mul, eNorm_mul]
    · rw [eNorm_mul, hI, one_mul, eNorm_mul, eNorm_mul]
    · exact le_of_eq (by
        rw [show (A j : ℂ) * (A j : ℂ) * v * w = (A j : ℂ) * v * ((A j : ℂ) * w) by ring,
          eNorm_mul ((A j : ℂ) * v) ((A j : ℂ) * w), eNorm_mul (A j : ℂ) v])
  have hs1 : ‖∑ j, (-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
      (A j : ℂ) * (A j : ℂ) * v * w)‖ₑ ≤ (∑ j, ‖(A j : ℂ)‖ₑ * ‖w‖ₑ * ‖G j‖ₑ) +
      (∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ) + ∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖(A j : ℂ) * w‖ₑ := by
    refine s1.trans ((Finset.sum_le_sum fun j _ => t j).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hg0 : ‖g0 * v * w‖ₑ = ‖g0‖ₑ * ‖v‖ₑ * ‖w‖ₑ := by rw [eNorm_mul, eNorm_mul]
  have hs2 : ‖∑ j, g j * w * G j‖ₑ ≤ ∑ j, ‖g j‖ₑ * ‖w‖ₑ * ‖G j‖ₑ :=
    s2.trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [eNorm_mul, eNorm_mul]))
  have hs3 : ‖∑ j, g j * v * Gw j‖ₑ ≤ ∑ j, ‖g j‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ :=
    s3.trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [eNorm_mul, eNorm_mul]))
  calc _ ≤ ‖(∑ j, (-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
        (A j : ℂ) * (A j : ℂ) * v * w)) + g0 * v * w‖ₑ +
        ‖(∑ j, g j * w * G j) + ∑ j, g j * v * Gw j‖ₑ := le_rfl
    _ ≤ (‖∑ j, (-(Complex.I * ((A j : ℂ) * w * G j)) + Complex.I * ((A j : ℂ) * v * Gw j) +
        (A j : ℂ) * (A j : ℂ) * v * w)‖ₑ + ‖g0 * v * w‖ₑ) +
        (‖∑ j, g j * w * G j‖ₑ + ‖∑ j, g j * v * Gw j‖ₑ) :=
        add_le_add (eNorm_add_le _ _) (eNorm_add_le _ _)
    _ ≤ _ := by
        rw [hg0]
        calc _ ≤ ((∑ j, ‖(A j : ℂ)‖ₑ * ‖w‖ₑ * ‖G j‖ₑ) + (∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ) +
              (∑ j, ‖(A j : ℂ)‖ₑ * ‖v‖ₑ * ‖(A j : ℂ) * w‖ₑ) + ‖g0‖ₑ * ‖v‖ₑ * ‖w‖ₑ) +
              ((∑ j, ‖g j‖ₑ * ‖w‖ₑ * ‖G j‖ₑ) + ∑ j, ‖g j‖ₑ * ‖v‖ₑ * ‖Gw j‖ₑ) := by
              gcongr
          _ = _ := by ring

/-! ## Hölder for three factors (lower integrals) -/

theorem lintegral_mul3_le_362' {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ * eLpNorm h 2 μ := by
  have e : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ = eLpNorm (f * g * h) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf.mul hg).mul hh)]
    simp only [Pi.mul_apply, eNorm_mul]
  rw [e]
  have e1 : eLpNorm (f * g * h) 1 μ ≤ eLpNorm (f * g) 2 μ * eLpNorm h 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f * g) (f := h) (p := 2) (q := 2) (r := 1)
      (by norm_num)
  have e2 : eLpNorm (f * g) 2 μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 3) (q := 6) (r := 2) (by norm_num)
  exact e1.trans (mul_le_mul_left e2 _)

/-! ## The form bound -/

/-- A smooth cut-off, `1` on `B̄(4/5)`, supported in `B̄(9/10)`. -/
def cutB : ContDiffBump (0 : R3) := ⟨4 / 5, 9 / 10, by norm_num, by norm_num⟩

def cutC (x : R3) : ℂ := (cutB x : ℂ)

theorem cutC_contDiff : ContDiff ℝ ∞ cutC :=
  Complex.ofRealCLM.contDiff.comp cutB.contDiff

theorem cutC_hasCompactSupport : HasCompactSupport cutC :=
  cutB.hasCompactSupport.comp_left Complex.ofReal_zero

theorem tsupport_cutC : tsupport cutC ⊆ ball (0 : R3) 1 := by
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  rw [cutB.tsupport_eq]
  exact closedBall_subset_ball (by norm_num [cutB])

theorem cutC_eq_one {x : R3} (hx : x ∈ closedBall (0 : R3) (3 / 4)) : cutC x = 1 := by
  have : x ∈ closedBall (0 : R3) cutB.rIn :=
    closedBall_subset_closedBall (by norm_num [cutB]) hx
  simp [cutC, cutB.one_of_mem_closedBall this]

theorem eLpNorm_vol_eq_μB {f : R3 → ℂ} (p : ℝ≥0∞)
    (h0 : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → f x = 0) : eLpNorm f p volume = eLpNorm f p μB := by
  have : f =ᵐ[volume] (ball (0 : R3) 1).indicator f := h0.mono fun x hx => by
    by_cases h : x ∈ ball (0 : R3) 1
    · simp [Set.indicator_apply, h]
    · simp [Set.indicator_apply, h, hx h]
  rw [eLpNorm_congr_ae this,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]

theorem eLpNorm_le_h1NormB {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) :
    eLpNorm u 2 μB ≤ ENNReal.ofReal (h1NormB u G) ∧
      ∀ j, eLpNorm (G j) 2 μB ≤ ENNReal.ofReal (h1NormB u G) := by
  unfold h1NormB
  have hs : 0 ≤ ∑ j, (eLpNorm (G j) 2 μB).toReal ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, fun j => ?_⟩
  · refine (ENNReal.le_ofReal_iff_toReal_le hu.eLpNorm_ne_top (Real.sqrt_nonneg _)).2
      ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
    linarith
  · refine (ENNReal.le_ofReal_iff_toReal_le (hG j).eLpNorm_ne_top (Real.sqrt_nonneg _)).2
      ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
    have := Finset.single_le_sum (f := fun j => (eLpNorm (G j) 2 μB).toReal ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (eLpNorm u 2 μB).toReal]

theorem aemeasurable_tri {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    AEMeasurable (fun x => ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) μ :=
  (hf.eNorm.mul hg.eNorm).mul hh.eNorm

theorem lintegral_tri_le {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) {a b c : ℝ≥0∞}
    (ha : eLpNorm f 3 μ ≤ a) (hb : eLpNorm g 6 μ ≤ b) (hc : eLpNorm h 2 μ ≤ c) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤ a * b * c :=
  (lintegral_mul3_le_362' hf hg hh).trans (by gcongr)

theorem lintegral_sum3_le {μ : Measure R3} {F : Fin 3 → R3 → ℝ≥0∞}
    (hF : ∀ j, AEMeasurable (F j) μ) {c : ℝ≥0∞} (hc : ∀ j, ∫⁻ x, F j x ∂μ ≤ c) :
    ∫⁻ x, ∑ j, F j x ∂μ ≤ 3 * c := by
  rw [lintegral_finsetSum' _ fun j _ => hF j]
  calc ∑ j, ∫⁻ x, F j x ∂μ ≤ ∑ _j : Fin 3, c := Finset.sum_le_sum fun j _ => hc j
    _ = 3 * c := by simp

/-- **The form bound.** There is a universal `C < ⊤` with
`∫_B |Q_P - Q_0| ≤ C (a + a²) ‖u‖_{H¹(B)} ‖w‖_{H¹(B)}` for `u ∈ H¹(B)`, `w ∈ H¹₀(B)`, `PotL3Le a P`. -/
theorem exists_lintegral_potPart_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (P : MagPot) (a : ℝ), 0 ≤ a →
    PotL3Le a P → ∀ u G, IsH1B u G → ∀ w Gw, IsH10B w Gw →
      ∫⁻ x, ‖magIntegrand P u G w Gw x - magIntegrand zeroPotF u G w Gw x‖ₑ ∂μB ≤
        C * (ENNReal.ofReal a + ENNReal.ofReal a ^ 2) * ENNReal.ofReal (h1NormB u G) *
          ENNReal.ofReal (h1NormB w Gw) := by
  obtain ⟨K, hK, hS⟩ := exists_eLpNorm_six_le_weak
  -- bound of the cut-off's gradient
  obtain ⟨Cm, hCm⟩ : ∃ C : ℝ, ∀ j x, ‖pd j cutC x‖ ≤ C := by
    have h := fun j => (continuous_pd cutC_contDiff j).bounded_above_of_compact_support
      (cutC_hasCompactSupport.fderiv_apply (𝕜 := ℝ) _)
    choose C hC using h
    exact ⟨∑ j, |C j|, fun j x => (hC j x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  set κ : ℝ≥0∞ := K * 3 * (1 + ENNReal.ofReal Cm) with hκ
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (by simp))
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  refine ⟨12 * κ + 3 * κ ^ 2 + κ, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by simp) hκt, ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hκt)⟩, hκt⟩,
    fun P a ha hP u G hu w Gw hw => ?_⟩
  set a' := ENNReal.ofReal a
  set U := ENNReal.ofReal (h1NormB u G)
  set W := ENNReal.ofReal (h1NormB w Gw)
  have huL2 : MemLp u 2 μB := hu.1.1
  have hGL2 : ∀ j, MemLp (G j) 2 μB := hu.1.2.1
  obtain ⟨hUu, hUG⟩ := eLpNorm_le_h1NormB (G := G) huL2 hGL2
  have hwB : MemLp w 2 μB := hw.1.restrict _
  have hGwB : ∀ j, MemLp (Gw j) 2 μB := fun j => (hw.2.2.1 j).restrict _
  obtain ⟨hWw, hWG⟩ := eLpNorm_le_h1NormB (G := Gw) hwB hGwB
  -- the cut-off `ũ = m u ∈ H¹₀(B)`
  have hũ := hu.mul_isH10B cutC_contDiff cutC_hasCompactSupport tsupport_cutC
  set ũ : R3 → ℂ := fun x => cutC x * u x with hũdef
  have hcut1 : ∀ x, ‖cutC x‖ ≤ 1 := fun x => by
    simp only [cutC, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg cutB.nonneg]; exact cutB.le_one
  have hgradũ : ∀ j, eLpNorm (fun x => cutC x * G j x + pd j cutC x * u x) 2 μB ≤
      (1 + ENNReal.ofReal Cm) * U := by
    intro j
    have h1 : eLpNorm (fun x => cutC x * G j x) 2 μB ≤ U := by
      refine (eLpNorm_mono (cutC_contDiff.continuous.aestronglyMeasurable.mul
        (hGL2 j).aestronglyMeasurable) fun x => ?_).trans (hUG j)
      rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hcut1 x)
    have h2 : eLpNorm (fun x => pd j cutC x * u x) 2 μB ≤ ENNReal.ofReal Cm * U := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u)
        ((continuous_pd cutC_contDiff j).aestronglyMeasurable.mul huL2.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_) 2).trans (by gcongr)
      rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hCm j x) (norm_nonneg _)
    refine (eLpNorm_add_le (f := fun x => cutC x * G j x) (g := fun x => pd j cutC x * u x)
      (by norm_num)).trans ?_
    rw [add_mul, one_mul]; exact add_le_add h1 h2
  have hũ6 : eLpNorm ũ 6 volume ≤ κ * U := by
    refine (hS hũ.1 hũ.2.2.1 hũ.2.2.2.1 hũ.2.2.2.2).trans ?_
    have : ∀ j, eLpNorm (fun x => cutC x * G j x + pd j cutC x * u x) 2 volume ≤
        (1 + ENNReal.ofReal Cm) * U := fun j => by
      rw [eLpNorm_vol_eq_μB 2 (gradient_zero_off_ball hũ.1 hũ.2.2.1 hũ.2.2.2.1 hũ.2.2.2.2 j)]
      exact hgradũ j
    calc K * ∑ j, eLpNorm (fun x => cutC x * G j x + pd j cutC x * u x) 2 volume
        ≤ K * ∑ _j : Fin 3, (1 + ENNReal.ofReal Cm) * U := by
          gcongr K * ?_; exact Finset.sum_le_sum fun j _ => this j
      _ = κ * U := by
          simp only [hκ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
  have hw6 : eLpNorm w 6 volume ≤ κ * W := by
    refine (hS hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2).trans ?_
    have : ∀ j, eLpNorm (Gw j) 2 volume ≤ W := fun j => by
      rw [eLpNorm_vol_eq_μB 2 (gradient_zero_off_ball hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 j)]
      exact hWG j
    calc K * ∑ j, eLpNorm (Gw j) 2 volume ≤ K * ∑ _j : Fin 3, W := by
          gcongr K * ?_; exact Finset.sum_le_sum fun j _ => this j
      _ = K * 3 * 1 * W := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
      _ ≤ κ * W := by rw [hκ]; gcongr; exact le_self_add
  have hũ6B : eLpNorm ũ 6 μB ≤ κ * U := (eLpNorm_restrict_le _ _ _ _).trans hũ6
  have hw6B : eLpNorm w 6 μB ≤ κ * W := (eLpNorm_restrict_le _ _ _ _).trans hw6
  -- measurability on `μB`
  have hAm : ∀ j, AEStronglyMeasurable (fun x => (P.A j x : ℂ)) μB := fun j =>
    (hP.1 j).aestronglyMeasurable.restrict
  have hg0m : AEStronglyMeasurable P.g0 μB := hP.2.1.aestronglyMeasurable.restrict
  have hgm : ∀ j, AEStronglyMeasurable (P.g j) μB := fun j =>
    (hP.2.2.1 j).aestronglyMeasurable.restrict
  have hũm : AEStronglyMeasurable ũ μB := hũ.2.1.aestronglyMeasurable.restrict
  have hwm : AEStronglyMeasurable w μB := hwB.aestronglyMeasurable
  have hGm : ∀ j, AEStronglyMeasurable (G j) μB := fun j => (hGL2 j).aestronglyMeasurable
  have hGwm : ∀ j, AEStronglyMeasurable (Gw j) μB := fun j => (hGwB j).aestronglyMeasurable
  have hAwm : ∀ j, AEStronglyMeasurable (fun x => (P.A j x : ℂ) * w x) μB := fun j =>
    (hAm j).mul hwm
  -- the potentials' norms on `μB`
  have hAB : ∀ j, eLpNorm (fun x => (P.A j x : ℂ)) 3 μB ≤ a' := fun j =>
    (eLpNorm_restrict_le _ _ _ _).trans (hP.2.2.2.2.1 j)
  have hg0B : eLpNorm P.g0 3 μB ≤ a' := (eLpNorm_restrict_le _ _ _ _).trans hP.2.2.2.2.2.1
  have hgB : ∀ j, eLpNorm (P.g j) 3 μB ≤ a' := fun j =>
    (eLpNorm_restrict_le _ _ _ _).trans (hP.2.2.2.2.2.2 j)
  have hAw : ∀ j, eLpNorm (fun x => (P.A j x : ℂ) * w x) 2 μB ≤ a' * (κ * W) := fun j =>
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := fun x => (P.A j x : ℂ)) (f := w) (p := 3) (q := 6)
      (r := 2) (μ := μB) (by norm_num)).trans (mul_le_mul' (hAB j) hw6B)
  -- pointwise: replace `u` by `ũ` where the potentials live
  have hae : ∀ᵐ x ∂μB, ‖magIntegrand P u G w Gw x - magIntegrand zeroPotF u G w Gw x‖ₑ =
      ‖potPart (fun j => P.A j x) (P.g0 x) (fun j => P.g j x) (ũ x) (w x) (fun j => G j x)
        (fun j => Gw j x)‖ₑ := by
    refine ae_restrict_of_ae (hP.2.2.2.1.mono fun x hx => ?_)
    rw [magIntegrand_sub_zero]
    by_cases hb : x ∈ closedBall (0 : R3) (3 / 4)
    · simp only [hũdef, cutC_eq_one hb, one_mul]
    · obtain ⟨hA0, hg00, hg0⟩ := hx hb
      have e1 : (fun j => P.A j x) = fun _ => 0 := funext hA0
      have e2 : (fun j => P.g j x) = fun _ => 0 := funext hg0
      rw [e1, e2, hg00, potPart_zero (u x) (ũ x)]
  rw [lintegral_congr_ae hae]
  have hpt : ∀ x, ‖potPart (fun j => P.A j x) (P.g0 x) (fun j => P.g j x) (ũ x) (w x)
      (fun j => G j x) (fun j => Gw j x)‖ₑ ≤
      (∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ) + (∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ) +
      (∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖(P.A j x : ℂ) * w x‖ₑ) +
      ‖P.g0 x‖ₑ * ‖ũ x‖ₑ * ‖w x‖ₑ +
      (∑ j, ‖P.g j x‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ) + ∑ j, ‖P.g j x‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ :=
    fun x => enorm_potPart_le _ _ _ _ _ _ _
  refine (lintegral_mono hpt).trans ?_
  have m2 : AEMeasurable (fun x => ∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ) μB :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_tri (hAm j) hũm (hGwm j)
  have m3 : AEMeasurable (fun x => ∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖(P.A j x : ℂ) * w x‖ₑ) μB :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_tri (hAm j) hũm (hAwm j)
  have m4 : AEMeasurable (fun x => ‖P.g0 x‖ₑ * ‖ũ x‖ₑ * ‖w x‖ₑ) μB :=
    aemeasurable_tri hg0m hũm hwm
  have m5 : AEMeasurable (fun x => ∑ j, ‖P.g j x‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ) μB :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_tri (hgm j) hwm (hGm j)
  have m6 : AEMeasurable (fun x => ∑ j, ‖P.g j x‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ) μB :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_tri (hgm j) hũm (hGwm j)
  rw [lintegral_add_right' _ m6, lintegral_add_right' _ m5, lintegral_add_right' _ m4,
    lintegral_add_right' _ m3, lintegral_add_right' _ m2]
  have i1 : ∫⁻ x, ∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ ∂μB ≤ 3 * (a' * (κ * W) * U) :=
    lintegral_sum3_le (F := fun j x => ‖(P.A j x : ℂ)‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ)
      (fun j => aemeasurable_tri (hAm j) hwm (hGm j))
      (fun j => lintegral_tri_le (hAm j) hwm (hGm j) (hAB j) hw6B (hUG j))
  have i2 : ∫⁻ x, ∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ ∂μB ≤ 3 * (a' * (κ * U) * W) :=
    lintegral_sum3_le (F := fun j x => ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ)
      (fun j => aemeasurable_tri (hAm j) hũm (hGwm j))
      (fun j => lintegral_tri_le (hAm j) hũm (hGwm j) (hAB j) hũ6B (hWG j))
  have i3 : ∫⁻ x, ∑ j, ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖(P.A j x : ℂ) * w x‖ₑ ∂μB ≤
      3 * (a' * (κ * U) * (a' * (κ * W))) :=
    lintegral_sum3_le (F := fun j x => ‖(P.A j x : ℂ)‖ₑ * ‖ũ x‖ₑ * ‖(P.A j x : ℂ) * w x‖ₑ)
      (fun j => aemeasurable_tri (hAm j) hũm (hAwm j))
      (fun j => lintegral_tri_le (hAm j) hũm (hAwm j) (hAB j) hũ6B (hAw j))
  have i4 : ∫⁻ x, ‖P.g0 x‖ₑ * ‖ũ x‖ₑ * ‖w x‖ₑ ∂μB ≤ a' * (κ * U) * W :=
    lintegral_tri_le hg0m hũm hwm hg0B hũ6B hWw
  have i5 : ∫⁻ x, ∑ j, ‖P.g j x‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ ∂μB ≤ 3 * (a' * (κ * W) * U) :=
    lintegral_sum3_le (F := fun j x => ‖P.g j x‖ₑ * ‖w x‖ₑ * ‖G j x‖ₑ)
      (fun j => aemeasurable_tri (hgm j) hwm (hGm j))
      (fun j => lintegral_tri_le (hgm j) hwm (hGm j) (hgB j) hw6B (hUG j))
  have i6 : ∫⁻ x, ∑ j, ‖P.g j x‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ ∂μB ≤ 3 * (a' * (κ * U) * W) :=
    lintegral_sum3_le (F := fun j x => ‖P.g j x‖ₑ * ‖ũ x‖ₑ * ‖Gw j x‖ₑ)
      (fun j => aemeasurable_tri (hgm j) hũm (hGwm j))
      (fun j => lintegral_tri_le (hgm j) hũm (hGwm j) (hgB j) hũ6B (hWG j))
  calc _ ≤ 3 * (a' * (κ * W) * U) + 3 * (a' * (κ * U) * W) + 3 * (a' * (κ * U) * (a' * (κ * W))) +
        a' * (κ * U) * W + 3 * (a' * (κ * W) * U) + 3 * (a' * (κ * U) * W) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add i1 i2) i3) i4) i5) i6
    _ = (13 * κ * a' + 3 * κ ^ 2 * a' ^ 2) * U * W := by ring
    _ ≤ ((13 * κ * a' + 3 * κ ^ 2 * a' ^ 2) + (13 * κ * a' ^ 2 + 3 * κ ^ 2 * a')) * U * W := by
        gcongr ?_ * _ * _; exact le_self_add
    _ = (12 * κ + 3 * κ ^ 2 + κ) * (a' + a' ^ 2) * U * W := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.exists_lintegral_potPart_le
