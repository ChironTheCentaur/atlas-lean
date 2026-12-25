/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D

/-!
# The `W^{1,2}` back end of Calderón (RC1 rung R3d)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, §4.1 (recovery), with Haberman's Lemma 7.2 route.
`HabermanLogRatioTest3D` builds the Alessandrini test `w = G h` from `γ ∈ W^{1,3}`; the only
uses of `∇γ ∈ L³` there are the `L³` bounds of `a`, which the Fourier-side back end does not
need. This file repeats the conductivity lemmas with `∇γ ∈ L²` (`HabConductivityW12`), the weak
product rule for the test (`hasWeakGrad_habW12`, same proof), and closes the back end:

* `ae_eq_of_habPotHat_eq_W12`: `q̂_{a₁} = q̂_{a₂}` ⇒ `γ₁ = γ₂` a.e., through
  `habermanTestDensity_of_weakGrad`, `habermanAlessandriniBridge_of_density`,
  `ae_eq_of_alessandrini` and `WeakGradZeroR3.ae_eq_exp_of_hasWeakGrad`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12LogRatioTest3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

section One

/-- A `W^{1,2}` conductivity in Haberman's setting: measurable, `c ≤ γ ≤ C`, `γ = 1` off the
ball of radius `R` (with gradient representative `0` there), `∇γ ∈ L²` a weak gradient. -/
structure HabConductivityW12 (γ : R3 → ℝ) (dγ : R3 → R3) (c C R : ℝ) : Prop where
  meas : Measurable γ
  meas_grad : Measurable dγ
  pos : 0 < c
  lower : ∀ x, c ≤ γ x
  upper : ∀ x, γ x ≤ C
  out : ∀ x, R < ‖x‖ → γ x = 1
  out_grad : ∀ x, R < ‖x‖ → dγ x = 0
  grad2 : MemLp dγ 2 volume
  weak : HasWeakGrad γ dγ

namespace HabConductivityW12

variable {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ} (hγ : HabConductivityW12 γ dγ c C R)
include hγ

theorem pos_at (x : R3) : 0 < γ x := lt_of_lt_of_le hγ.pos (hγ.lower x)

theorem exp_two_habF (x : R3) : γ x = Real.exp (2 * habF γ x) := by
  unfold habF
  rw [show 2 * (1 / 2 * Real.log (γ x)) = Real.log (γ x) by ring, Real.exp_log (hγ.pos_at x)]

theorem abs_habF_le (x : R3) : |habF γ x| ≤ habK c C := by
  have h := abs_log_le_habK hγ.pos (hγ.lower x) (hγ.upper x)
  unfold habF
  rw [abs_mul]
  have : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  rw [this]
  linarith [abs_nonneg (Real.log (γ x))]

theorem habF_out (x : R3) (hx : R < ‖x‖) : habF γ x = 0 := by
  simp [habF, hγ.out x hx]

theorem habA_out (x : R3) (hx : R < ‖x‖) : habA γ dγ x = 0 := by
  simp [habA, hγ.out_grad x hx]

theorem measurable_habF : Measurable (habF γ) :=
  (Real.measurable_log.comp hγ.meas).const_mul _

theorem measurable_habA : Measurable (habA γ dγ) :=
  ((hγ.meas.const_mul 2).inv).smul hγ.meas_grad

theorem norm_habA_le (x : R3) : ‖habA γ dγ x‖ ≤ (2 * c)⁻¹ * ‖dγ x‖ := by
  unfold habA
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := hγ.pos_at x; positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact inv_anti₀ (by have := hγ.pos; positivity) (by linarith [hγ.lower x])

theorem memLp_habA_two : MemLp (habA γ dγ) 2 volume :=
  hγ.grad2.of_le_mul (c := (2 * c)⁻¹) hγ.measurable_habA.aestronglyMeasurable
    (Eventually.of_forall hγ.norm_habA_le)

theorem memLp_habA {p : ℝ≥0∞} (hp : p ≤ 2) : MemLp (habA γ dγ) p volume :=
  memLp_of_out hγ.habA_out hp hγ.memLp_habA_two

theorem integrable_habA : Integrable (habA γ dγ) volume :=
  memLp_one_iff_integrable.1 (hγ.memLp_habA (by norm_num))

theorem integrable_norm_habA_sq : Integrable (fun x => ‖habA γ dγ x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hγ.measurable_habA.aestronglyMeasurable).1
    (hγ.memLp_habA (by norm_num))

theorem memLp_habF (p : ℝ≥0∞) : MemLp (habF γ) p volume :=
  memLp_of_bound_out hγ.habF_out hγ.measurable_habF.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact hγ.abs_habF_le x) p

theorem integrable_habF : Integrable (habF γ) volume :=
  memLp_one_iff_integrable.1 (hγ.memLp_habF 1)

theorem memLp_grad_two : MemLp dγ 2 volume := hγ.grad2

theorem memLp_sub_one : MemLp (fun x => γ x - 1) 2 volume := by
  refine memLp_of_bound_out (R := R) (K := C + 1) (fun x (hx : R < ‖x‖) => by simp [hγ.out x hx])
    (hγ.meas.sub_const 1).aestronglyMeasurable (fun x => ?_) 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hγ.pos_at x, hγ.upper x]

/-- **Weak chain rule for `log`:** `∇(½ log γ) = (2γ)⁻¹ ∇γ`. -/
theorem hasWeakGrad_habF : HasWeakGrad (habF γ) (habA γ dγ) := by
  set S : ℝ → ℝ := fun t => 1 / 2 * Real.log (1 + t) with hS_def
  have hpos : ∀ t : ℝ, -1 < t → 0 < 1 + t := fun t ht => by linarith
  have hder : ∀ t : ℝ, -1 < t → HasDerivAt S (1 / 2 * (1 / (1 + t))) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := (hasDerivAt_id' t).const_add 1
    exact (h1.log (hpos t ht).ne').const_mul (1 / 2)
  have hc := hγ.pos
  have hcC : c ≤ C := (hγ.lower 0).trans (hγ.upper 0)
  have hsub : Icc (c - 1) (C - 1) ⊆ Ioi (-1 : ℝ) := fun t ht => by
    simp only [mem_Ioi]; linarith [ht.1]
  have hSc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S (Ioi (-1 : ℝ)) :=
    contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).log fun t ht =>
      (hpos t ht).ne')
  have key := hasWeakGrad_comp_Icc isOpen_Ioi hsub hSc (M := habK c C)
    (L := 1 / 2 * (1 / c))
    (fun t ht => by
      have h := abs_log_le_habK hc (by linarith [ht.1] : c ≤ 1 + t) (by linarith [ht.2])
      simp only [hS_def, abs_mul]
      have : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
      rw [this]; linarith [abs_nonneg (Real.log (1 + t))])
    (fun t ht => by
      have ht' : -1 < t := hsub ht
      rw [(hder t ht').deriv, abs_of_pos (by have := hpos t ht'; positivity)]
      have : 1 / (1 + t) ≤ 1 / c := one_div_le_one_div_of_le hc (by linarith [ht.1])
      linarith)
    hγ.memLp_sub_one hγ.memLp_grad_two (HasWeakGrad.sub_const 1 hγ.memLp_sub_one hγ.weak)
    (fun x => by linarith [hγ.lower x]) (fun x => by linarith [hγ.upper x])
  refine HasWeakGrad.congr' key (fun x => ?_) (fun x => ?_)
  · simp only [hS_def, habF]
    rw [show 1 + (γ x - 1) = γ x by ring]
  · have hx : -1 < γ x - 1 := by linarith [hγ.pos_at x]
    rw [(hder _ hx).deriv, habA, show 1 + (γ x - 1) = γ x by ring]
    congr 1
    have := hγ.pos_at x
    field_simp

end HabConductivityW12

end One

section Two

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **The log-ratio test.** `∇(G h) = G (h (a₁ + a₂) + (a₁ - a₂))` weakly. -/
theorem hasWeakGrad_habW12 (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R) :
    HasWeakGrad (fun x => habG γ₁ γ₂ x * habH γ₁ γ₂ x)
      (fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
        (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) := by
  set K := habK c₁ C₁ + habK c₂ C₂ with hK
  have hF₁ := hγ₁.memLp_habF 2
  have hF₂ := hγ₂.memLp_habF 2
  have hA₁ := hγ₁.memLp_habA (p := 2) (by norm_num)
  have hA₂ := hγ₂.memLp_habA (p := 2) (by norm_num)
  have hu : ∀ x, |habF γ₁ x + habF γ₂ x| ≤ K := fun x =>
    (abs_add_le _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have huw := HasWeakGrad.add hF₁ hF₂ hA₁ hA₂ hγ₁.hasWeakGrad_habF hγ₂.hasWeakGrad_habF
  -- chain rule for `exp - 1`
  have hder : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t := fun t =>
    (Real.hasDerivAt_exp t).sub_const 1
  have hSc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => Real.exp s - 1) univ :=
    (Real.contDiff_exp.sub contDiff_const).contDiffOn
  have key := hasWeakGrad_comp_Icc isOpen_univ (subset_univ (Icc (-K) K)) hSc
    (M := Real.exp K + 1) (L := Real.exp K)
    (fun t ht => by
      have : Real.exp t ≤ Real.exp K := Real.exp_le_exp.2 ht.2
      rw [abs_le]; constructor <;> linarith [Real.exp_pos t])
    (fun t ht => by
      rw [(hder t).deriv, abs_of_pos (Real.exp_pos t)]; exact Real.exp_le_exp.2 ht.2)
    (hF₁.add hF₂) (hA₁.add hA₂) huw (fun x => (abs_le.1 (hu x)).1) (fun x => (abs_le.1 (hu x)).2)
  have hgw : HasWeakGrad (fun x => habG γ₁ γ₂ x - 1)
      (fun x => habG γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)) :=
    HasWeakGrad.congr' key (fun x => rfl) (fun x => by rw [(hder _).deriv]; rfl)
  -- the factors
  have hGm : Measurable (habG γ₁ γ₂) :=
    Real.measurable_exp.comp (hγ₁.measurable_habF.add hγ₂.measurable_habF)
  have hGb : ∀ x, habG γ₁ γ₂ x ≤ Real.exp K := fun x =>
    Real.exp_le_exp.2 (abs_le.1 (hu x)).2
  have hg2 : MemLp (fun x => habG γ₁ γ₂ x - 1) 2 volume := by
    refine memLp_of_bound_out (R := R) (K := Real.exp K + 1)
      (fun x (hx : R < ‖x‖) => by simp [habG, hγ₁.habF_out x hx, hγ₂.habF_out x hx])
      (hGm.sub_const 1).aestronglyMeasurable (fun x => ?_) 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hGb x, Real.exp_pos (habF γ₁ x + habF γ₂ x), show
      habG γ₁ γ₂ x = Real.exp (habF γ₁ x + habF γ₂ x) from rfl]
  have hdg2 : MemLp (fun x => habG γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)) 2 volume :=
    (hA₁.add hA₂).of_le_mul (c := Real.exp K)
      (hGm.smul (hγ₁.measurable_habA.add hγ₂.measurable_habA)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (show 0 < habG γ₁ γ₂ x from Real.exp_pos _), Pi.add_apply]
        exact mul_le_mul_of_nonneg_right (hGb x) (norm_nonneg _))
  have hH2 : MemLp (habH γ₁ γ₂) 2 volume := hF₁.sub hF₂
  have hv := HabermanBrownProduct3D.MemLp.memL2Loc hH2
  have hdv : ∀ e, MemL2Loc fun x => inner ℝ (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x) e := fun e =>
    HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const (hA₁.sub hA₂) e)
  have hvw := HasWeakGrad.sub hF₁ hF₂ hA₁ hA₂ hγ₁.hasWeakGrad_habF hγ₂.hasWeakGrad_habF
  have hP := hasWeakGrad_const_add_mul 1 hg2 hdg2 hgw hv hdv hvw
  refine HasWeakGrad.congr' hP (fun x => ?_) (fun x => ?_)
  · simp only [habH]; ring
  · simp only [add_sub_cancel]
    module

/-- **The `W^{1,2}` back end (Haberman Lemma 7.2 route)**: for `γᵢ ∈ W^{1,2}` with
`c ≤ γᵢ ≤ C`, equal Fourier transforms of the potentials, `q̂_{a₁} = q̂_{a₂}` with
`aᵢ = ∇ ½ log γᵢ`, give `γ₁ = γ₂` a.e. (Schwartz density, Alessandrini test `w = G h`,
`a₁ = a₂` a.e., then `∇(f₁ - f₂) = 0`). -/
theorem ae_eq_of_habPotHat_eq_W12 (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hq : habPotHat (habA γ₁ dγ₁) = habPotHat (habA γ₂ dγ₂)) : γ₁ =ᵐ[volume] γ₂ := by
  set K := habK c₁ C₁ + habK c₂ C₂ with hK
  have hK0 : 0 ≤ K := add_nonneg (habK_nonneg _ _) (habK_nonneg _ _)
  have hA₁ := hγ₁.memLp_habA (p := 2) (by norm_num)
  have hA₂ := hγ₂.memLp_habA (p := 2) (by norm_num)
  have hu : ∀ x, |habF γ₁ x + habF γ₂ x| ≤ K := fun x =>
    (abs_add_le _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have hh : ∀ x, |habH γ₁ γ₂ x| ≤ K := fun x =>
    (abs_sub _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have hGm : Measurable (habG γ₁ γ₂) :=
    Real.measurable_exp.comp (hγ₁.measurable_habF.add hγ₂.measurable_habF)
  have hHm : Measurable (habH γ₁ γ₂) := hγ₁.measurable_habF.sub hγ₂.measurable_habF
  have hGb : ∀ x, habG γ₁ γ₂ x ≤ Real.exp K := fun x =>
    Real.exp_le_exp.2 (abs_le.1 (hu x)).2
  have hGp : ∀ x, 0 < habG γ₁ γ₂ x := fun x => Real.exp_pos _
  have hwb : ∀ x, |habG γ₁ γ₂ x * habH γ₁ γ₂ x| ≤ Real.exp K * K := fun x => by
    rw [abs_mul, abs_of_pos (hGp x)]
    exact mul_le_mul (hGb x) (hh x) (abs_nonneg _) (Real.exp_pos _).le
  have hwout : ∀ x, R < ‖x‖ → habG γ₁ γ₂ x * habH γ₁ γ₂ x = 0 := fun x hx => by
    simp [habH, hγ₁.habF_out x hx, hγ₂.habF_out x hx]
  have hwm : Measurable fun x => habG γ₁ γ₂ x * habH γ₁ γ₂ x := hGm.mul hHm
  have hAm : Measurable fun x => habA γ₁ dγ₁ x + habA γ₂ dγ₂ x :=
    hγ₁.measurable_habA.add hγ₂.measurable_habA
  have hBm : Measurable fun x => habA γ₁ dγ₁ x - habA γ₂ dγ₂ x :=
    hγ₁.measurable_habA.sub hγ₂.measurable_habA
  have hdwm : Measurable fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
      (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)) :=
    hGm.smul ((hHm.smul hAm).add hBm)
  -- `‖∇w‖ ≤ e^K (K + 1) (‖a₁‖ + ‖a₂‖)`
  have hdw : MemLp (fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
      (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) 2 volume := by
    refine (hA₁.norm.add hA₂.norm).of_le_mul (c := Real.exp K * (K + 1))
      hdwm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have n1 : ‖habA γ₁ dγ₁ x + habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
      norm_add_le _ _
    have n2 : ‖habA γ₁ dγ₁ x - habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
      norm_sub_le _ _
    have hs : 0 ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hGp x), Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg hs]
    have n3 : ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
        (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖ ≤ (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hh x, abs_nonneg (habH γ₁ γ₂ x), norm_nonneg (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)]
    calc habG γ₁ γ₂ x * ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
          (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖
        ≤ Real.exp K * ((K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖)) :=
          mul_le_mul (hGb x) n3 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp K * (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by ring
  -- the two pairings
  have hpair : ∀ {a : R3 → R3}, Measurable a → MemLp a 2 volume →
      Integrable (fun x => ‖a x‖ ^ 2) volume →
      Integrable (fun x => ‖a x‖ ^ 2 * (habG γ₁ γ₂ x * habH γ₁ γ₂ x) -
        inner ℝ (habG γ₁ γ₂ x • (habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
          (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) (a x)) volume := by
    intro a ham ha2 hsq
    have I1 : Integrable (fun x => ‖a x‖ ^ 2 * (habG γ₁ γ₂ x * habH γ₁ γ₂ x)) volume := by
      refine (hsq.const_mul (Real.exp K * K)).mono'
        ((ham.norm.pow_const 2).mul hwm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hwb x) (by positivity)
    have I2 : Integrable (fun x => inner ℝ (habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
        (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) (a x)) volume := by
      refine (integrable_mul_of_memLp_two hdw.norm ha2.norm).mono'
        (Measurable.inner hdwm ham).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    exact I1.sub I2
  have hwi : Integrable (fun x => habG γ₁ γ₂ x * habH γ₁ γ₂ x) volume :=
    memLp_one_iff_integrable.1 (memLp_of_bound_out hwout hwm.aestronglyMeasurable
      (fun x => by rw [Real.norm_eq_abs]; exact hwb x) 1)
  have hD := habermanTestDensity_of_weakGrad hA₁ hA₂ hwi hwb (hasCompactSupport_of_out hwout) hdw
    (hasWeakGrad_habW12 hγ₁ hγ₂)
  have hB := habermanAlessandriniBridge_of_density hγ₁.integrable_habA
    hγ₁.integrable_norm_habA_sq hγ₂.integrable_habA hγ₂.integrable_norm_habA_sq hD
  have ha := ae_eq_of_alessandrini hGp
    (hpair hγ₁.measurable_habA hA₁ hγ₁.integrable_norm_habA_sq)
    (hpair hγ₂.measurable_habA hA₂ hγ₂.integrable_norm_habA_sq) (hB hq)
  exact ae_eq_exp_of_hasWeakGrad hγ₁.exp_two_habF hγ₂.exp_two_habF hγ₁.integrable_habF
    hγ₂.integrable_habF hγ₁.hasWeakGrad_habF hγ₂.hasWeakGrad_habF ha

end Two

end MathlibExt.Analysis.Scattering.W12LogRatioTest3D
