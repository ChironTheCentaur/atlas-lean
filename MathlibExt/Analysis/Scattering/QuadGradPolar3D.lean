/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradPropF3D
public import MathlibExt.Analysis.Scattering.QuadGradGreen3D

/-!
# Quadratic expansion and polarization (Lemmas E and P)

Rung R4 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3 Lemma E, §4 Lemma P).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### Pointwise bounds -/

lemma norm_serF_le (b : L1 Z3) (x : R3) : ‖serF ⇑b x‖ ≤ ‖b‖ := by
  rw [serF, L1.norm_eq b]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa [norm_smul, norm_ex] using L1.summable b
  · congr 1; funext k; rw [norm_smul, norm_ex, one_mul]

/-- Sup bounds on the class: `|Aᵢⱼ|, |q| ≤ C_W |M|`. -/
lemma abs_entry_le {a M : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : EntryOK a M f) (x : R3) :
    |f x| ≤ CW * |M| := by
  obtain ⟨c, -, hrep, hn⟩ := exists_wienerRep ha hf.1 hf.2.1
  have hc : ‖c‖ ≤ CW * |M| :=
    hn.trans (mul_le_mul_of_nonneg_left (sqrt_le_abs_of_le_sq hf.2.2) CW_nonneg)
  by_cases hx : x ∈ boxB
  · have := norm_serF_le c x
    rw [hrep x hx, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans hc
  · have hx' : x ∉ tsupport f := fun h => hx (cubeK_subset_boxB ha.le (hf.2.1 h))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]
    exact mul_nonneg CW_nonneg (abs_nonneg _)

/-- Prop F from the representation, with pointwise bounds on `w = u − v` and `∇w`. -/
theorem exists_isSmallSol_bound_of_rep {aK : ℝ} (haK : 0 < aK) {P : QGCoeff} {v χ : R3 → ℝ}
    {d : FwdData} (hr : FourierRep aK P v χ d) (hd : d.IsReal) (hv : ContDiff ℝ 3 v)
    (hharm : ∀ x, lap v x = 0) {cχ m r₀ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hsmall : 64 * LamOf d * cχ * m ≤ 1) (hr₀ : 32 * LamOf d * m ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u ∧ ∀ x, |u x - v x| ≤ 32 * LamOf d * m ^ 2 ∧
      ∀ j, |pd j u x - pd j v x| ≤ 32 * LamOf d * m ^ 2 := by
  obtain ⟨a, hao, har, ha, hfix⟩ := exists_fixedPoint_Phi_oddReal d hd hχ hV hsmall
  refine ⟨ufun v a, ⟨(contDiff_ufun hfix hv).contDiffOn, fun x hx => ufun_solves haK hfix har hr hv
    hharm hx, fun x hx => ufun_eq_on_boundary hao hx, ?_⟩, fun x => ⟨?_, fun j => ?_⟩⟩
  · have hw : (fun x => ufun v a x - v x) = wfun a := funext fun x => by simp [ufun]
    rw [hw]
    obtain ⟨hs, hle⟩ := xNormLe_wfun hao
    exact ⟨hs, hle.trans (ha.trans hr₀)⟩
  · have : ufun v a x - v x = wfun a x := by simp [ufun]
    rw [this, wfun]
    exact (Complex.abs_re_le_norm _).trans ((norm_serF_le _ x).trans
      ((norm_mulE_le _ _ _).trans ha))
  · have hdu : pd j (ufun v a) = fun x => pd j v x + pd j (wfun a) x :=
      pd_add j (hv.differentiable (by norm_num)) ((contDiff_wfun hfix).differentiable (by norm_num))
    rw [hdu]
    simp only [add_sub_cancel_left]
    rw [pd_wfun hfix]
    exact (Complex.abs_re_le_norm _).trans ((norm_serF_le _ x).trans
      ((norm_Dop_le _ _).trans ha))

end MathlibExt.Analysis.Scattering.QuadGradForward3D
