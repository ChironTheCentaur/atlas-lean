/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStabilityWitness3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Lax–Milgram for a small magnetic form (Theorem A example, step C2)

For a potential `P` with measurable data bounded by a small `a` (`IsSmallPot a P`), the real form
`b(U, V) = Re ∫_B magIntegrand P (w_U, G_U, conj w_V, conj G_V)` on `hSpace` is bounded and coercive,
so every bounded real functional is represented (`hilbert_lax_milgram_exists_unique`). The Re/Im trick
then gives complex equations against every `IsH10B` test.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

/-- Measurable potential data bounded by `a`. -/
def IsSmallPot (a : ℝ) (P : MagPot) : Prop :=
  (∀ j, Measurable (P.A j)) ∧ Measurable P.g0 ∧ (∀ j, Measurable (P.g j)) ∧
    (∀ j x, |P.A j x| ≤ a) ∧ (∀ x, ‖P.g0 x‖ ≤ a) ∧ ∀ j x, ‖P.g j x‖ ≤ a

theorem norm_mul_le_of {z₁ z₂ : ℂ} {α β : ℝ} (h₁ : ‖z₁‖ ≤ α) (h₂ : ‖z₂‖ ≤ β) :
    ‖z₁ * z₂‖ ≤ α * β := by
  rw [norm_mul]; exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

/-- **Pointwise bound of the integrand.** -/
theorem norm_magIntegrand_le {P : MagPot} {a p q : ℝ} (ha : 0 ≤ a) (x : E3)
    (hA : ∀ j, |P.A j x| ≤ a) (hg0 : ‖P.g0 x‖ ≤ a) (hg : ∀ j, ‖P.g j x‖ ≤ a)
    {u w : E3 → ℂ} {G Gw : Fin 3 → E3 → ℂ} (hu : ‖u x‖ ≤ p) (hG : ∀ j, ‖G j x‖ ≤ p)
    (hw : ‖w x‖ ≤ q) (hGw : ∀ j, ‖Gw j x‖ ≤ q) :
    ‖magIntegrand P u G w Gw x‖ ≤ (3 * (1 + a) ^ 2 + 7 * a) * p * q := by
  have hp : 0 ≤ p := (norm_nonneg _).trans hu
  have hq : 0 ≤ q := (norm_nonneg _).trans hw
  have hAc : ∀ j, ‖(P.A j x : ℂ)‖ ≤ a := fun j => by rw [Complex.norm_real]; exact hA j
  have h1 : ∀ j, ‖G j x + Complex.I * (P.A j x : ℂ) * u x‖ ≤ (1 + a) * p := fun j => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    nlinarith [hG j, mul_le_mul (hAc j) hu (norm_nonneg _) ha, norm_nonneg (u x)]
  have h2 : ∀ j, ‖Gw j x - Complex.I * (P.A j x : ℂ) * w x‖ ≤ (1 + a) * q := fun j => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    nlinarith [hGw j, mul_le_mul (hAc j) hw (norm_nonneg _) ha, norm_nonneg (w x)]
  have h3 : ∀ j, ‖P.g j x * (G j x * w x + u x * Gw j x)‖ ≤ a * (2 * (p * q)) := fun j => by
    refine norm_mul_le_of (hg j) ((norm_add_le _ _).trans ?_)
    have := norm_mul_le_of (hG j) hw
    have := norm_mul_le_of hu (hGw j)
    linarith
  have h4 : ‖P.g0 x * u x * w x‖ ≤ a * p * q := norm_mul_le_of (norm_mul_le_of hg0 hu) hw
  unfold magIntegrand
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl))
    (norm_sum_le _ _)).trans ?_
  simp only [Fin.sum_univ_three]
  have e : ∀ j, ‖(G j x + Complex.I * (P.A j x : ℂ) * u x) *
      (Gw j x - Complex.I * (P.A j x : ℂ) * w x)‖ ≤ (1 + a) * p * ((1 + a) * q) := fun j =>
    norm_mul_le_of (h1 j) (h2 j)
  nlinarith [e 0, e 1, e 2, h3 0, h3 1, h3 2, h4, mul_nonneg hp hq, mul_nonneg ha (mul_nonneg hp hq)]

theorem re_ge_neg_norm (z : ℂ) : -‖z‖ ≤ z.re := by
  have := Complex.abs_re_le_norm z
  rw [abs_le] at this; exact this.1

/-- **Pointwise coercivity of the integrand.** -/
theorem re_magIntegrand_conj_ge {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : E3)
    (hA : ∀ j, |P.A j x| ≤ a) (hg0 : ‖P.g0 x‖ ≤ a) (hg : ∀ j, ‖P.g j x‖ ≤ a)
    (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ) :
    (1 / 2 - a) * ∑ j, ‖G j x‖ ^ 2 - 7 * a * ‖u x‖ ^ 2 ≤
      (magIntegrand P u G (fun y => conj (u y)) (fun j y => conj (G j y)) x).re := by
  have hAc : ∀ j, ‖(P.A j x : ℂ)‖ ≤ a := fun j => by rw [Complex.norm_real]; exact hA j
  set z : Fin 3 → ℂ := fun j => G j x + Complex.I * (P.A j x : ℂ) * u x
  have hz : ∀ j, (z j * (conj (G j x) - Complex.I * (P.A j x : ℂ) * conj (u x))).re =
      ‖z j‖ ^ 2 := fun j => by
    have : conj (G j x) - Complex.I * (P.A j x : ℂ) * conj (u x) = conj (z j) := by
      simp [z, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [this, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hzG : ∀ j, ‖G j x‖ ^ 2 ≤ 2 * ‖z j‖ ^ 2 + 2 * a ^ 2 * ‖u x‖ ^ 2 := fun j => by
    have h : ‖G j x‖ ≤ ‖z j‖ + a * ‖u x‖ := by
      have e : G j x = z j - Complex.I * (P.A j x : ℂ) * u x := by simp [z]
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hAc j) (norm_nonneg _)
    nlinarith [norm_nonneg (G j x), norm_nonneg (z j), mul_nonneg ha (norm_nonneg (u x)),
      sq_nonneg (‖z j‖ - a * ‖u x‖)]
  have hg0t : -(a * ‖u x‖ ^ 2) ≤ (P.g0 x * u x * conj (u x)).re := by
    refine le_trans ?_ (re_ge_neg_norm _)
    rw [norm_mul, norm_mul, Complex.norm_conj, neg_le_neg_iff, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg0) (norm_nonneg _))
      (norm_nonneg _) |>.trans_eq (by ring)
  have hgt : ∀ j, (P.g j x * (G j x * conj (u x) + u x * conj (G j x))).re ≤
      a * (‖G j x‖ ^ 2 + ‖u x‖ ^ 2) := fun j => by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_mul_le_of (hg j) ((norm_add_le _ _).trans (le_of_eq (by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])))).trans ?_
    nlinarith [sq_nonneg (‖G j x‖ - ‖u x‖), norm_nonneg (G j x), norm_nonneg (u x)]
  unfold magIntegrand
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Fin.sum_univ_three]
  rw [hz 0, hz 1, hz 2]
  nlinarith [hzG 0, hzG 1, hzG 2, hgt 0, hgt 1, hgt 2, hg0t, sq_nonneg ‖u x‖,
    mul_nonneg ha (sq_nonneg ‖u x‖), mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg ha (sq_nonneg ‖u x‖))]

/-! ### Linearity of the integrand -/

theorem magIntegrand_add_left (P : MagPot) (u v : E3 → ℂ) (G Gv : Fin 3 → E3 → ℂ)
    (w : E3 → ℂ) (Gw : Fin 3 → E3 → ℂ) (x : E3) :
    magIntegrand P (fun y => u y + v y) (fun j y => G j y + Gv j y) w Gw x =
      magIntegrand P u G w Gw x + magIntegrand P v Gv w Gw x := by
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem magIntegrand_smul_left (P : MagPot) (c : ℂ) (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ)
    (w : E3 → ℂ) (Gw : Fin 3 → E3 → ℂ) (x : E3) :
    magIntegrand P (fun y => c * u y) (fun j y => c * G j y) w Gw x =
      c * magIntegrand P u G w Gw x := by
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem magIntegrand_add_right (P : MagPot) (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ)
    (w v : E3 → ℂ) (Gw Gv : Fin 3 → E3 → ℂ) (x : E3) :
    magIntegrand P u G (fun y => w y + v y) (fun j y => Gw j y + Gv j y) x =
      magIntegrand P u G w Gw x + magIntegrand P u G v Gv x := by
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem magIntegrand_smul_right (P : MagPot) (c : ℂ) (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ)
    (w : E3 → ℂ) (Gw : Fin 3 → E3 → ℂ) (x : E3) :
    magIntegrand P u G (fun y => c * w y) (fun j y => c * Gw j y) x =
      c * magIntegrand P u G w Gw x := by
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem aestronglyMeasurable_magIntegrand {P : MagPot} {μ : Measure E3}
    (hA : ∀ j, Measurable (P.A j)) (hg0 : Measurable P.g0) (hg : ∀ j, Measurable (P.g j))
    {u w : E3 → ℂ} {G Gw : Fin 3 → E3 → ℂ} (hu : AEStronglyMeasurable u μ)
    (hG : ∀ j, AEStronglyMeasurable (G j) μ) (hw : AEStronglyMeasurable w μ)
    (hGw : ∀ j, AEStronglyMeasurable (Gw j) μ) :
    AEStronglyMeasurable (magIntegrand P u G w Gw) μ := by
  have hAc : ∀ j, AEStronglyMeasurable (fun x => (P.A j x : ℂ)) μ := fun j =>
    (Complex.measurable_ofReal.comp (hA j)).aestronglyMeasurable
  unfold magIntegrand
  refine ((Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).add ?_).sub
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
  · exact ((hG j).add ((aestronglyMeasurable_const.mul (hAc j)).mul hu)).mul
      ((hGw j).sub ((aestronglyMeasurable_const.mul (hAc j)).mul hw))
  · exact (hg0.aestronglyMeasurable.mul hu).mul hw
  · exact (hg j).aestronglyMeasurable.mul (((hG j).mul hw).add (hu.mul (hGw j)))

/-! ### The form on `hSpace` -/

/-- The integrand of `b(U, V)`. -/
def bInt (P : MagPot) (U V : hSpace) (x : E3) : ℂ :=
  magIntegrand P (wOf U) (GOf U) (fun y => conj (wOf V y)) (fun j y => conj (GOf V j y)) x

/-- The constant of the pointwise bound. -/
def cB (a : ℝ) : ℝ := 3 * (1 + a) ^ 2 + 7 * a

theorem norm_bInt_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (U V : hSpace)
    (x : E3) : ‖bInt P U V x‖ ≤ cB a * ‖(U : VS) x‖ * ‖(V : VS) x‖ :=
  norm_magIntegrand_le ha x (fun j => hP.2.2.2.1 j x) (hP.2.2.2.2.1 x) (fun j => hP.2.2.2.2.2 j x)
    (norm_cptL_le _ _) (fun j => norm_cptL_le _ _)
    (by rw [Complex.norm_conj]; exact norm_cptL_le _ _)
    (fun j => by rw [Complex.norm_conj]; exact norm_cptL_le _ _)

theorem aestronglyMeasurable_bInt {P : MagPot} {a : ℝ} (hP : IsSmallPot a P) (U V : hSpace)
    {μ : Measure E3} (hμ : μ ≪ volume) : AEStronglyMeasurable (bInt P U V) μ := by
  have hc : ∀ (W : hSpace) (k : Fin 4), AEStronglyMeasurable (fun x => cptL k ((W : VS) x)) μ :=
    fun W k => ((memLp_cpt W k).aestronglyMeasurable).mono_ac hμ
  exact aestronglyMeasurable_magIntegrand hP.1 hP.2.1 hP.2.2.1 (hc U 0) (fun j => hc U j.succ)
    (Complex.continuous_conj.comp_aestronglyMeasurable (hc V 0))
    (fun j => Complex.continuous_conj.comp_aestronglyMeasurable (hc V j.succ))

theorem integrable_norm_mul (U V : VS) : Integrable (fun x => ‖U x‖ * ‖V x‖) :=
  memLp_one_iff_integrable.1 ((memLp_norm U).mul (memLp_norm V))

theorem integrable_bInt {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (U V : hSpace) :
    Integrable (bInt P U V) μB := by
  refine Integrable.mono' (((integrable_norm_mul U V).const_mul (cB a)).restrict) 
    (aestronglyMeasurable_bInt hP U V Measure.restrict_le_self.absolutelyContinuous)
    (Eventually.of_forall fun x => ?_)
  rw [← mul_assoc]; exact norm_bInt_le ha hP U V x

theorem cB_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cB a := by unfold cB; positivity

theorem norm_integral_bInt_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (U V : hSpace) : ‖∫ x, bInt P U V x ∂μB‖ ≤ cB a * ‖U‖ * ‖V‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖bInt P U V x‖ ∂μB ≤ ∫ x, cB a * (‖(U : VS) x‖ * ‖(V : VS) x‖) ∂μB :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          (((integrable_norm_mul U V).const_mul (cB a)).restrict)
          (Eventually.of_forall fun x => by dsimp only; rw [← mul_assoc]; exact norm_bInt_le ha hP U V x)
    _ ≤ ∫ x, cB a * (‖(U : VS) x‖ * ‖(V : VS) x‖) :=
        setIntegral_le_integral ((integrable_norm_mul U V).const_mul (cB a))
          (Eventually.of_forall fun x => mul_nonneg (cB_nonneg ha)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ cB a * ‖U‖ * ‖V‖ := by
        rw [integral_const_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (cB_nonneg ha)
        have := integral_mul_le_two (memLp_norm (U : VS)) (memLp_norm (V : VS))
        rwa [eLpNorm_norm_toReal, eLpNorm_norm_toReal] at this

/-! ### Bilinearity -/

theorem magIntegrand_congr_pt {P : MagPot} {x : E3} {u u' w w' : E3 → ℂ}
    {G G' Gw Gw' : Fin 3 → E3 → ℂ} (hu : u x = u' x) (hG : ∀ j, G j x = G' j x)
    (hw : w x = w' x) (hGw : ∀ j, Gw j x = Gw' j x) :
    magIntegrand P u G w Gw x = magIntegrand P u' G' w' Gw' x := by
  simp only [magIntegrand, hu, hG, hw, hGw]

theorem cpt_add_ae (U V : hSpace) (k : Fin 4) :
    ∀ᵐ x ∂volume, cptL k (((U + V : hSpace) : VS) x) = cptL k ((U : VS) x) + cptL k ((V : VS) x) := by
  filter_upwards [Lp.coeFn_add (U : VS) (V : VS)] with x hx
  rw [Submodule.coe_add, hx, Pi.add_apply, map_add]

theorem cpt_smul_ae (c : ℝ) (U : hSpace) (k : Fin 4) :
    ∀ᵐ x ∂volume, cptL k (((c • U : hSpace) : VS) x) = (c : ℂ) * cptL k ((U : VS) x) := by
  filter_upwards [Lp.coeFn_smul c (U : VS)] with x hx
  rw [Submodule.coe_smul, hx, Pi.smul_apply, map_smul, Complex.real_smul]

theorem cpt_all_add_ae (U V : hSpace) : ∀ᵐ x ∂volume, ∀ k : Fin 4,
    cptL k (((U + V : hSpace) : VS) x) = cptL k ((U : VS) x) + cptL k ((V : VS) x) :=
  ae_all_iff.2 (cpt_add_ae U V)

theorem cpt_all_smul_ae (c : ℝ) (U : hSpace) : ∀ᵐ x ∂volume, ∀ k : Fin 4,
    cptL k (((c • U : hSpace) : VS) x) = (c : ℂ) * cptL k ((U : VS) x) :=
  ae_all_iff.2 (cpt_smul_ae c U)

theorem bInt_add_left (P : MagPot) (U U' V : hSpace) :
    ∀ᵐ x ∂μB, bInt P (U + U') V x = bInt P U V x + bInt P U' V x := by
  filter_upwards [ae_restrict_of_ae (cpt_all_add_ae U U')] with x hx
  rw [bInt, magIntegrand_congr_pt (u' := fun y => wOf U y + wOf U' y)
    (G' := fun j y => GOf U j y + GOf U' j y) (hx 0) (fun j => hx j.succ) rfl (fun j => rfl),
    magIntegrand_add_left]
  rfl

theorem bInt_smul_left (P : MagPot) (c : ℝ) (U V : hSpace) :
    ∀ᵐ x ∂μB, bInt P (c • U) V x = (c : ℂ) * bInt P U V x := by
  filter_upwards [ae_restrict_of_ae (cpt_all_smul_ae c U)] with x hx
  rw [bInt, magIntegrand_congr_pt (u' := fun y => (c : ℂ) * wOf U y)
    (G' := fun j y => (c : ℂ) * GOf U j y) (hx 0) (fun j => hx j.succ) rfl (fun j => rfl),
    magIntegrand_smul_left]
  rfl

theorem bInt_add_right (P : MagPot) (U V V' : hSpace) :
    ∀ᵐ x ∂μB, bInt P U (V + V') x = bInt P U V x + bInt P U V' x := by
  filter_upwards [ae_restrict_of_ae (cpt_all_add_ae V V')] with x hx
  rw [bInt, magIntegrand_congr_pt (w' := fun y => conj (wOf V y) + conj (wOf V' y))
    (Gw' := fun j y => conj (GOf V j y) + conj (GOf V' j y)) rfl (fun j => rfl)
    (by simp only [wOf]; rw [hx 0, map_add]) (fun j => by simp only [GOf]; rw [hx j.succ, map_add]),
    magIntegrand_add_right]
  rfl

theorem bInt_smul_right (P : MagPot) (c : ℝ) (U V : hSpace) :
    ∀ᵐ x ∂μB, bInt P U (c • V) x = (c : ℂ) * bInt P U V x := by
  filter_upwards [ae_restrict_of_ae (cpt_all_smul_ae c V)] with x hx
  rw [bInt, magIntegrand_congr_pt (w' := fun y => (c : ℂ) * conj (wOf V y))
    (Gw' := fun j y => (c : ℂ) * conj (GOf V j y)) rfl (fun j => rfl)
    (by simp only [wOf]; rw [hx 0, map_mul, Complex.conj_ofReal])
    (fun j => by simp only [GOf]; rw [hx j.succ, map_mul, Complex.conj_ofReal]),
    magIntegrand_smul_right]
  rfl

/-- **The real form** `b(U, V) = Re ∫_B bInt`. -/
def bForm {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) :
    hSpace →L[ℝ] hSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun U V => (∫ x, bInt P U V x ∂μB).re)
      (fun U U' V => by
        rw [integral_congr_ae (bInt_add_left P U U' V),
          integral_add (integrable_bInt ha hP U V) (integrable_bInt ha hP U' V), Complex.add_re])
      (fun c U V => by
        rw [integral_congr_ae (bInt_smul_left P c U V), integral_const_mul, smul_eq_mul,
          Complex.re_ofReal_mul])
      (fun U V V' => by
        rw [integral_congr_ae (bInt_add_right P U V V'),
          integral_add (integrable_bInt ha hP U V) (integrable_bInt ha hP U V'), Complex.add_re])
      (fun c U V => by
        rw [integral_congr_ae (bInt_smul_right P c U V), integral_const_mul, smul_eq_mul,
          Complex.re_ofReal_mul]))
    (cB a) fun U V => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_integral_bInt_le ha hP U V)

theorem bForm_apply {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (U V : hSpace) :
    bForm ha hP U V = (∫ x, bInt P U V x ∂μB).re := rfl

/-! ### Poincaré in squared form and coercivity -/

theorem toReal_eLpNorm_sq {f : E3 → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
  norm_num

theorem sum_sq_le_three (y : Fin 3 → ℝ) : (∑ j, y j) ^ 2 ≤ 3 * ∑ j, y j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 1 - y 2), sq_nonneg (y 0 - y 2)]

/-- **Poincaré, squared**: `∫ |w|² ≤ KP Σ ∫ |Gⱼ|²` on `hSpace`. -/
theorem exists_poincare_sq : ∃ KP : ℝ, 0 ≤ KP ∧ ∀ U : hSpace,
    ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2 := by
  obtain ⟨K, hK, hP⟩ := exists_eLpNorm_two_le_weak
  refine ⟨3 * K.toReal ^ 2, by positivity, fun U => ?_⟩
  have hw0 : ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → wOf U x = 0 := by
    filter_upwards [zero_off_of_mem U] with x hx hxB
    simp [wOf, hx hxB]
  have hb := hP (memLp_wOf U) (memLp_GOf U) (weak_of_mem U) hw0
  have hfin : ∀ j, eLpNorm (GOf U j) 2 volume ≠ ⊤ := fun j => (memLp_GOf U j).eLpNorm_ne_top
  have hr : (eLpNorm (wOf U) 2 volume).toReal ≤
      K.toReal * ∑ j, (eLpNorm (GOf U j) 2 volume).toReal := by
    rw [← ENNReal.toReal_sum fun j _ => hfin j, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK (ENNReal.sum_ne_top.2 fun j _ => hfin j)) hb
  rw [← toReal_eLpNorm_sq (memLp_wOf U)]
  simp_rw [← toReal_eLpNorm_sq (memLp_GOf U _)]
  calc (eLpNorm (wOf U) 2 volume).toReal ^ 2
      ≤ (K.toReal * ∑ j, (eLpNorm (GOf U j) 2 volume).toReal) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
    _ = K.toReal ^ 2 * (∑ j, (eLpNorm (GOf U j) 2 volume).toReal) ^ 2 := by ring
    _ ≤ K.toReal ^ 2 * (3 * ∑ j, (eLpNorm (GOf U j) 2 volume).toReal ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_le_three _) (by positivity)
    _ = _ := by ring

theorem setIntegral_ball_eq (U : hSpace) (f : EV → ℝ) (hf : f 0 = 0) :
    ∫ x in ball (0 : E3) 1, f ((U : VS) x) = ∫ x, f ((U : VS) x) :=
  setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [zero_off_of_mem U] with x hx hxB
    rw [hx hxB, hf])

theorem integrable_bInt_volume {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (U V : hSpace) : Integrable (bInt P U V) volume := by
  refine Integrable.mono' ((integrable_norm_mul U V).const_mul (cB a))
    (aestronglyMeasurable_bInt hP U V (Measure.AbsolutelyContinuous.refl _))
    (Eventually.of_forall fun x => ?_)
  rw [← mul_assoc]; exact norm_bInt_le ha hP U V x

/-- **Coercivity of `bForm`.** If `a (1 + 7 KP) ≤ 1/4` then `‖U‖² ≤ 4 (1 + KP) b(U, U)`. -/
theorem bForm_coercive {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (hKP : 0 ≤ KP)
    (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) (U : hSpace) :
    ‖U‖ ^ 2 ≤ 4 * (1 + KP) * bForm ha hP U U := by
  have ha1 : a ≤ 1 := by nlinarith
  set s := ∑ j, ∫ x, ‖GOf U j x‖ ^ 2 with hs
  set m := ∫ x, ‖wOf U x‖ ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  have hm := hPo U
  have hb : (1 / 2 - a) * s - 7 * a * m ≤ bForm ha hP U U := by
    have hI := integrable_bInt ha hP U U
    have hGi : ∀ j, Integrable (fun x => ‖GOf U j x‖ ^ 2) μB := fun j =>
      (integrable_sq_norm (memLp_GOf U j)).restrict
    have hwi : Integrable (fun x => ‖wOf U x‖ ^ 2) μB := (integrable_sq_norm (memLp_wOf U)).restrict
    have hGB : ∀ j, ∫ x, ‖GOf U j x‖ ^ 2 ∂μB = ∫ x, ‖GOf U j x‖ ^ 2 := fun j =>
      setIntegral_ball_eq U (fun v => ‖cptL j.succ v‖ ^ 2) (by simp)
    have hwB : ∫ x, ‖wOf U x‖ ^ 2 ∂μB = m :=
      setIntegral_ball_eq U (fun v => ‖cptL 0 v‖ ^ 2) (by simp)
    rw [bForm_apply, show (∫ x, bInt P U U x ∂μB).re = RCLike.re (∫ x, bInt P U U x ∂μB) from rfl,
      ← integral_re hI]
    calc (1 / 2 - a) * s - 7 * a * m
        = ∫ x, ((1 / 2 - a) * ∑ j, ‖GOf U j x‖ ^ 2 - 7 * a * ‖wOf U x‖ ^ 2) ∂μB := by
          rw [integral_sub ((integrable_finsetSum _ fun j _ => hGi j).const_mul _)
            (hwi.const_mul _), integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun j _ => hGi j, hwB]
          rw [Finset.sum_congr rfl fun j _ => hGB j]
      _ ≤ ∫ x, RCLike.re (bInt P U U x) ∂μB :=
          integral_mono (((integrable_finsetSum _ fun j _ => hGi j).const_mul _).sub
            (hwi.const_mul _)) hI.re fun x =>
            re_magIntegrand_conj_ge ha ha1 x (fun j => hP.2.2.2.1 j x) (hP.2.2.2.2.1 x)
              (fun j => hP.2.2.2.2.2 j x) (wOf U) (GOf U)
  have hn := norm_sq_eq_sum U
  rw [hn]
  have : (1 / 2 - a) * s - 7 * a * m ≥ s / 4 - 7 * a * (m - KP * s) := by nlinarith
  nlinarith [mul_nonneg ha (sub_nonneg.2 hm), mul_nonneg hKP hs0]

/-! ### The right-hand side -/

theorem memLp_conj {f : E3 → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => conj (f x)) 2 volume :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

/-- The right-hand side functional `V ↦ Re (∫ c₀(V) conj f + Σⱼ ∫ c_{j+1}(V) conj Fⱼ)`. -/
def rhsL {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ} (hf : MemLp f 2 volume)
    (hF : ∀ j, MemLp (F j) 2 volume) : StrongDual ℝ hSpace :=
  Complex.reCLM.comp ((pairL 0 (memLp_conj hf) + ∑ j, pairL j.succ (memLp_conj (hF j))).comp
    hSpace.subtypeL)

/-- The size of the right-hand side. -/
def rhsC {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ} (_hf : MemLp f 2 volume)
    (_hF : ∀ j, MemLp (F j) 2 volume) : ℝ :=
  (eLpNorm f 2 volume).toReal + ∑ j, (eLpNorm (F j) 2 volume).toReal

theorem eLpNorm_conj {f : E3 → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (fun x => conj (f x)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (memLp_conj hf).aestronglyMeasurable hf.aestronglyMeasurable
    (Eventually.of_forall fun x => Complex.norm_conj _)

theorem abs_rhsL_le {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ} (hf : MemLp f 2 volume)
    (hF : ∀ j, MemLp (F j) 2 volume) (V : hSpace) : |rhsL hf hF V| ≤ rhsC hf hF * ‖V‖ := by
  simp only [rhsL, rhsC, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Submodule.subtypeL_apply]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  · rw [pairL_apply, mul_comm, ← eLpNorm_conj hf]
    exact norm_integral_cpt_mul_le _ 0 (memLp_conj hf)
  · rw [pairL_apply, mul_comm, ← eLpNorm_conj (hF j)]
    exact norm_integral_cpt_mul_le _ j.succ (memLp_conj (hF j))

/-! ### The Lax–Milgram solution -/

theorem cB_pos {a : ℝ} (ha : 0 ≤ a) : 0 < cB a := by unfold cB; positivity

/-- Lax–Milgram (existence) on `hSpace`, for an abstract coercive form. -/
theorem exists_eq_of_isCoercive {B : hSpace →L[ℝ] hSpace →L[ℝ] ℝ} (hB : IsCoercive B)
    (ℓ : StrongDual ℝ hSpace) : ∃ U : hSpace, ∀ V, B U V = ℓ V := by
  set T := hB.continuousLinearEquivOfBilin
  set g : hSpace := (InnerProductSpace.toDual ℝ hSpace).symm ℓ
  refine ⟨T.symm g, fun V => ?_⟩
  have h1 : inner ℝ (T (T.symm g)) V = B (T.symm g) V := hB.continuousLinearEquivOfBilin_apply _ _
  rw [← h1, T.apply_symm_apply g]
  exact InnerProductSpace.toDual_symm_apply

/-- **Lax–Milgram on `hSpace`**: a `U` with `b(U, V) = ℓ(V)` for all `V`, and `‖U‖ ≤ 4(1+KP) C`. -/
theorem exists_bForm_eq {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (hKP : 0 ≤ KP)
    (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2 volume) (hF : ∀ j, MemLp (F j) 2 volume) :
    ∃ U : hSpace, (∀ V, bForm ha hP U V = rhsL hf hF V) ∧
      ‖U‖ ≤ 4 * (1 + KP) * rhsC hf hF := by
  have hα : (0 : ℝ) < 1 / (4 * (1 + KP)) := by positivity
  have hco : ∀ U : hSpace, 1 / (4 * (1 + KP)) * ‖U‖ * ‖U‖ ≤ bForm ha hP U U := fun U => by
    have := bForm_coercive ha hP hKP hPo hsmall U
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hcoer : IsCoercive (bForm ha hP) := ⟨_, hα, hco⟩
  obtain ⟨U, hU⟩ := exists_eq_of_isCoercive hcoer (rhsL hf hF)
  refine ⟨U, hU, ?_⟩
  have hc := bForm_coercive ha hP hKP hPo hsmall U
  rw [hU U] at hc
  have hb := (le_abs_self _).trans (abs_rhsL_le hf hF U)
  have hC0 : 0 ≤ rhsC hf hF := by unfold rhsC; positivity
  rcases (norm_nonneg U).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖U‖ ^ 2 ≤ (4 * (1 + KP) * rhsC hf hF) * ‖U‖ := by nlinarith
    rw [sq] at this
    exact le_of_mul_le_mul_right this hpos

/-! ### The complex equation -/

theorem pd_const (c : ℂ) (j : Fin 3) (x : E3) : pd j (fun _ => c) x = 0 := by simp [pd]

theorem IsH10B.mul_I {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ} (h : IsH10B w Gw) :
    IsH10B (fun x => Complex.I * w x) (fun j x => Complex.I * Gw j x) := by
  have := h.mul (m := fun _ => Complex.I) contDiff_const (C := 1) (fun x => by simp)
    (fun j x => by rw [pd_const]; simp)
  simpa only [pd_const, zero_mul, add_zero] using this

/-- The complex right-hand side `R(w, Gw) = ∫ f w + Σⱼ ∫ Fⱼ Gwⱼ`. -/
def rhsC' (f : E3 → ℂ) (F : Fin 3 → E3 → ℂ) (w : E3 → ℂ) (Gw : Fin 3 → E3 → ℂ) : ℂ :=
  (∫ x, f x * w x) + ∑ j, ∫ x, F j x * Gw j x

theorem rhsC'_mul_I (f : E3 → ℂ) (F : Fin 3 → E3 → ℂ) (w : E3 → ℂ) (Gw : Fin 3 → E3 → ℂ) :
    rhsC' f F (fun x => Complex.I * w x) (fun j x => Complex.I * Gw j x) =
      Complex.I * rhsC' f F w Gw := by
  simp only [rhsC', mul_add, Finset.mul_sum, ← integral_const_mul]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  · exact Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

theorem magForm_mul_I (P : MagPot) (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ) (w : E3 → ℂ)
    (Gw : Fin 3 → E3 → ℂ) :
    magForm P u G (fun x => Complex.I * w x) (fun j x => Complex.I * Gw j x) =
      Complex.I * magForm P u G w Gw := by
  simp only [magForm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => magIntegrand_smul_right P _ u G w Gw x)

theorem pairL_conj_eq {f w : E3 → ℂ} (hf : MemLp f 2 volume) (k : Fin 4) (V : hSpace)
    (hV : (fun x => cptL k ((V : VS) x)) =ᵐ[volume] fun x => conj (w x)) :
    pairL k (memLp_conj hf) (V : VS) = conj (∫ x, f x * w x) := by
  rw [pairL_apply, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hV] with x hx
  rw [hx, map_mul, mul_comm]

/-- The real part of the equation, against every `IsH10B` test. -/
theorem re_magForm_eq {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ} (hf : MemLp f 2 volume) (hF : ∀ j, MemLp (F j) 2 volume)
    {U : hSpace} (hU : ∀ V, bForm ha hP U V = rhsL hf hF V) {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ}
    (hw : IsH10B w Gw) :
    (magForm P (wOf U) (GOf U) w Gw).re = (rhsC' f F w Gw).re := by
  obtain ⟨V, hV0, hVj⟩ := exists_hSpace_of_isH10B hw.conj
  have h1 := hU V
  rw [bForm_apply] at h1
  have hL : rhsL hf hF V = (conj (rhsC' f F w Gw)).re := by
    simp only [rhsL, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      Submodule.subtypeL_apply, rhsC', map_add, map_sum]
    rw [pairL_conj_eq hf 0 V hV0, Complex.add_re, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (pairL_conj_eq (hF j) j.succ V (hVj j))
  rw [hL, Complex.conj_re] at h1
  rw [← h1, magForm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hV0, ae_restrict_of_ae (ae_all_iff.2 hVj)] with x h0 hj
  refine magIntegrand_congr_pt rfl (fun j => rfl) ?_ (fun j => ?_)
  · change w x = conj (cptL 0 ((V : VS) x)); rw [h0, Complex.conj_conj]
  · change Gw j x = conj (cptL j.succ ((V : VS) x)); rw [hj j, Complex.conj_conj]

/-- `‖(w_U, G_U)‖_{H¹(B)} ≤ ‖U‖`. -/
theorem h1NormB_le (U : hSpace) : h1NormB (wOf U) (GOf U) ≤ ‖U‖ := by
  have hle : ∀ {g : E3 → ℂ}, MemLp g 2 volume →
      (eLpNorm g 2 μB).toReal ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := fun {g} hg => by
    rw [← toReal_eLpNorm_sq hg]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)) 2
  unfold h1NormB
  rw [← Real.sqrt_sq (norm_nonneg U), norm_sq_eq_sum]
  exact Real.sqrt_le_sqrt (add_le_add (hle (memLp_wOf U))
    (Finset.sum_le_sum fun j _ => hle (memLp_GOf U j)))

/-- **The `H¹₀(B)` solution operator of a small magnetic form**: for `f, Fⱼ ∈ L²` there is `z ∈ H¹₀(B)`
with `Q_P(z, w) = ∫ f w + Σⱼ ∫ Fⱼ ∂ⱼw` for every `w ∈ H¹₀(B)` and
`‖z‖_{H¹(B)} ≤ 4 (1 + KP) (‖f‖₂ + Σⱼ ‖Fⱼ‖₂)`. -/
theorem exists_h10_solve {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (hKP : 0 ≤ KP) (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2 volume) (hF : ∀ j, MemLp (F j) 2 volume) :
    ∃ z Gz, IsH10B z Gz ∧
      (∀ w Gw, IsH10B w Gw → magForm P z Gz w Gw = rhsC' f F w Gw) ∧
      h1NormB z Gz ≤ 4 * (1 + KP) * rhsC hf hF := by
  obtain ⟨U, hU, hb⟩ := exists_bForm_eq ha hP hKP hPo hsmall hf hF
  refine ⟨wOf U, GOf U, isH10B_of_mem U, fun w Gw hw => ?_, (h1NormB_le U).trans hb⟩
  have hre := re_magForm_eq ha hP hf hF hU hw
  have him := re_magForm_eq ha hP hf hF hU (IsH10B.mul_I hw)
  rw [magForm_mul_I, rhsC'_mul_I] at him
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_inj] at him
  exact Complex.ext hre him

end MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
