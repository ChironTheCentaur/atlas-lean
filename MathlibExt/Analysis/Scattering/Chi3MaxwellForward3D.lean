/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPropF3D
public import MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-!
# Forward problem for `∇×∇×u − k²u + P(u) = 0` on the PEC cube (χ⁽³⁾ line, rung R1)

`P(u)ᵢ = Σⱼₖₗ χᵢⱼₖₗ uⱼ ūₖ uₗ` (`Chi3MaxwellStability3D.polT`). This is Theorem K's forward problem
(`KerrMaxwellForward3D`, `KerrMaxwellForward3DLink`) with the scalar Kerr term `q (U·Ū) U` replaced
by the tensor term. Everything that does not see the nonlinearity is **reused unchanged**: the
weighted sequence space, the PEC reflections `RV`, the multiplier `L⁻¹` (`LinvV`), `χu = χv + χ·a`
(`UK`), the series `wfunK` and its link lemmas.

* `FC`, `PhiC`: the tensor term and the map `Φ(a) = −L⁻¹ RV[χ̂ ⋆ (U ⋆ Ū ⋆ U)]`.
* `norm_FC_le`, `norm_FC_sub_le`: with `‖χ̂ᵢⱼₖₗ‖ ≤ Λ` entrywise, `‖F‖ ≤ 3Λs³` and the Lipschitz
  bound `9Λs²‖U − U′‖` (the Kerr constants are `Λ` and `3Λ`).
* `exists_fixedPoint_PhiC`: if `c_k Λ c_χ m² ≤ 1/192`, a fixed point with `‖a‖ ≤ 48 c_k Λ m³`
  (ratio `75/128`, as for Kerr).
* `exists_isSmallSolC_of_rep`: from a Fourier representation of `χ`, `χ` (cutoff) and `χv`, a small
  solution in the sense of the frozen statement (`IsSmallSolT`).
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped ComplexConjugate BigOperators

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-! ### Triple sums over `Fin 3` -/

lemma sum3_mul (f g h : Fin 3 → ℝ) :
    ∑ j, ∑ k, ∑ m, f j * g k * h m = (∑ j, f j) * (∑ k, g k) * ∑ m, h m := by
  simp only [Fin.sum_univ_three]
  ring

/-! ### The tensor term -/

/-- The data of the tensor forward map: Theorem K's data (wave number, cutoff, `χv`; its scalar
coefficient is not used) and the weighted coefficient families of the 81 entries. -/
structure CFwdData where
  base : KFwdData
  xt : Fin 3 → Fin 3 → Fin 3 → Fin 3 → L1 Z3

variable (d : CFwdData)

/-- `Uⱼ ⋆ Ūₖ ⋆ Uₘ`. -/
def cubC (U : VC) (j k m : Fin 3) : L1 Z3 := cvw2 (cvw2 (U j) (conjL (U k))) (U m)

/-- The tensor term `(χ̂ ⋆ U ⋆ Ū ⋆ U)ₗ = Σⱼₖₘ χ̂ₗⱼₖₘ ⋆ Uⱼ ⋆ Ūₖ ⋆ Uₘ`, `U = χv + χ·a`. -/
def FC (a : VC) : VC :=
  WithLp.toLp 1 fun l => ∑ j, ∑ k, ∑ m, cvw2 (d.xt l j k m) (cubC (UK d.base a) j k m)

lemma FC_apply (a : VC) (l : Fin 3) :
    FC d a l = ∑ j, ∑ k, ∑ m, cvw2 (d.xt l j k m) (cubC (UK d.base a) j k m) := rfl

/-- `Φ(a) = −L⁻¹ RV[χ̂ ⋆ U ⋆ Ū ⋆ U]`. -/
def PhiC (a : VC) : VC := -LinvV d.base (RV (FC d a))

theorem isPEC_PhiC (a : VC) : IsPEC (PhiC d a) := by
  intro l t n
  have h := isPEC_LinvV d.base (isPEC_RV (FC d a)) l t n
  simp only [PhiC, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, h, mul_neg]

section estimates

variable {d} {cχ m Λ : ℝ}

lemma norm_cubC_le (U : VC) (j k m : Fin 3) : ‖cubC U j k m‖ ≤ ‖U j‖ * ‖U k‖ * ‖U m‖ := by
  unfold cubC
  refine (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_cvw2_le _ _).trans (le_of_eq (by rw [norm_conjL]))

/-- `Σⱼₖₘ Λ ‖Aⱼ‖‖Bₖ‖‖Cₘ‖ = Λ ‖A‖‖B‖‖C‖`. -/
lemma sum3_norm (Λ : ℝ) (A B C : VC) :
    ∑ j, ∑ k, ∑ m, Λ * (‖A j‖ * ‖B k‖ * ‖C m‖) = Λ * (‖A‖ * ‖B‖ * ‖C‖) := by
  rw [norm_VC A, norm_VC B, norm_VC C, ← sum3_mul]
  simp only [Finset.mul_sum]

lemma norm_FC_le (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ) {s : ℝ} {a : VC}
    (hU : ‖UK d.base a‖ ≤ s) : ‖FC d a‖ ≤ 3 * Λ * s ^ 3 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hU
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hx 0 0 0 0)
  set U := UK d.base a
  have hl : ∀ l, ‖FC d a l‖ ≤ Λ * s ^ 3 := fun l => by
    rw [FC_apply]
    calc ‖∑ j, ∑ k, ∑ m, cvw2 (d.xt l j k m) (cubC U j k m)‖
        ≤ ∑ j, ∑ k, ∑ m, Λ * (‖U j‖ * ‖U k‖ * ‖U m‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (norm_cvw2_le _ _).trans ?_
          exact mul_le_mul (hx l j k m) (norm_cubC_le U j k m) (norm_nonneg _) hΛ
      _ = Λ * (‖U‖ * ‖U‖ * ‖U‖) := sum3_norm Λ U U U
      _ ≤ Λ * (s * s * s) := by gcongr
      _ = Λ * s ^ 3 := by ring
  rw [norm_VC]
  calc ∑ l, ‖FC d a l‖ ≤ ∑ _l : Fin 3, Λ * s ^ 3 := Finset.sum_le_sum fun l _ => hl l
    _ = 3 * Λ * s ^ 3 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- `XⱼX̄ₖXₘ − YⱼȲₖYₘ = DⱼX̄ₖXₘ + YⱼD̄ₖXₘ + YⱼȲₖDₘ`, `D = X − Y`. -/
lemma cubC_sub (X Y : VC) (j k m : Fin 3) :
    cubC X j k m - cubC Y j k m = cvw2 (cvw2 ((X - Y) j) (conjL (X k))) (X m) +
      cvw2 (cvw2 (Y j) (conjL ((X - Y) k))) (X m) +
        cvw2 (cvw2 (Y j) (conjL (Y k))) ((X - Y) m) := by
  simp only [cubC, PiLp.sub_apply, conjL_sub, cvw2_sub_left, cvw2_sub_right]
  abel

lemma norm_cubC_sub_le (X Y : VC) (j k m : Fin 3) :
    ‖cubC X j k m - cubC Y j k m‖ ≤ ‖(X - Y) j‖ * ‖X k‖ * ‖X m‖ +
      ‖Y j‖ * ‖(X - Y) k‖ * ‖X m‖ + ‖Y j‖ * ‖Y k‖ * ‖(X - Y) m‖ := by
  rw [cubC_sub]
  have e : ∀ (A B C : L1 Z3), ‖cvw2 (cvw2 A (conjL B)) C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := fun A B C =>
    (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_cvw2_le _ _).trans (le_of_eq (by rw [norm_conjL]))) (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (e _ _ _)
    (e _ _ _))) (e _ _ _))

lemma norm_FC_sub_le (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ) {s : ℝ} {a b : VC}
    (ha : ‖UK d.base a‖ ≤ s) (hb : ‖UK d.base b‖ ≤ s) :
    ‖FC d a - FC d b‖ ≤ 9 * Λ * s ^ 2 * ‖UK d.base a - UK d.base b‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hx 0 0 0 0)
  set X := UK d.base a
  set Y := UK d.base b
  set D := X - Y
  have hD0 := norm_nonneg D
  have hl : ∀ l, ‖FC d a l - FC d b l‖ ≤ 3 * Λ * s ^ 2 * ‖D‖ := fun l => by
    rw [FC_apply, FC_apply]
    simp only [← Finset.sum_sub_distrib, ← cvw2_sub_right]
    calc ‖∑ j, ∑ k, ∑ m, cvw2 (d.xt l j k m) (cubC X j k m - cubC Y j k m)‖
        ≤ ∑ j, ∑ k, ∑ m, (Λ * (‖D j‖ * ‖X k‖ * ‖X m‖) + Λ * (‖Y j‖ * ‖D k‖ * ‖X m‖) +
            Λ * (‖Y j‖ * ‖Y k‖ * ‖D m‖)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (norm_cvw2_le _ _).trans ?_
          rw [← mul_add, ← mul_add]
          exact mul_le_mul (hx l j k m) (norm_cubC_sub_le X Y j k m) (norm_nonneg _) hΛ
      _ = Λ * (‖D‖ * ‖X‖ * ‖X‖) + Λ * (‖Y‖ * ‖D‖ * ‖X‖) + Λ * (‖Y‖ * ‖Y‖ * ‖D‖) := by
          simp only [Finset.sum_add_distrib, sum3_norm]
      _ ≤ Λ * (‖D‖ * s * s) + Λ * (s * ‖D‖ * s) + Λ * (s * s * ‖D‖) := by gcongr
      _ = 3 * Λ * s ^ 2 * ‖D‖ := by ring
  rw [norm_VC]
  calc ∑ l, ‖(FC d a - FC d b) l‖ ≤ ∑ _l : Fin 3, 3 * Λ * s ^ 2 * ‖D‖ :=
        Finset.sum_le_sum fun l _ => by rw [PiLp.sub_apply]; exact hl l
    _ = 9 * Λ * s ^ 2 * ‖D‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

lemma norm_PhiC_le (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ) {s : ℝ} {a : VC}
    (hU : ‖UK d.base a‖ ≤ s) : ‖PhiC d a‖ ≤ 24 * ck d.base.k * Λ * s ^ 3 := by
  rw [PhiC, norm_neg]
  calc ‖LinvV d.base (RV (FC d a))‖ ≤ ck d.base.k * ‖RV (FC d a)‖ := norm_LinvV_le d.base _
    _ ≤ ck d.base.k * (8 * (3 * Λ * s ^ 3)) := by
        gcongr
        · exact (ck_pos _).le
        · exact (norm_RV_le _).trans (by gcongr; exact norm_FC_le hx hU)
    _ = 24 * ck d.base.k * Λ * s ^ 3 := by ring

lemma norm_PhiC_sub_le (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ) (hχ : ‖d.base.chi‖ ≤ cχ) {s : ℝ}
    {a b : VC} (ha : ‖UK d.base a‖ ≤ s) (hb : ‖UK d.base b‖ ≤ s) :
    ‖PhiC d a - PhiC d b‖ ≤ 72 * ck d.base.k * Λ * cχ * s ^ 2 * ‖a - b‖ := by
  have e : PhiC d a - PhiC d b = -LinvV d.base (RV (FC d a - FC d b)) := by
    rw [PhiC, PhiC, RV_sub, LinvV_sub]; abel
  rw [e, norm_neg]
  calc ‖LinvV d.base (RV (FC d a - FC d b))‖ ≤ ck d.base.k * ‖RV (FC d a - FC d b)‖ :=
        norm_LinvV_le d.base _
    _ ≤ ck d.base.k * (8 * (9 * Λ * s ^ 2 * (cχ * ‖a - b‖))) := by
        have hs : 0 ≤ s := (norm_nonneg _).trans ha
        have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hx 0 0 0 0)
        gcongr
        · exact (ck_pos _).le
        · refine (norm_RV_le _).trans ?_
          gcongr
          exact (norm_FC_sub_le hx ha hb).trans (by gcongr; exact norm_UK_sub_le hχ a b)
    _ = 72 * ck d.base.k * Λ * cχ * s ^ 2 * ‖a - b‖ := by ring

end estimates

/-- **Prop. F_C (i), coefficient form.** If `‖χ‖ ≤ c_χ`, `‖V‖ ≤ m`, `‖χ̂ᵢⱼₖₗ‖ ≤ Λ` for all
entries and `c_k Λ c_χ m² ≤ 1/192`, then `Φ` has a fixed point `a` with `‖a‖ ≤ 48 c_k Λ m³`; it
is a `75/128`-contraction on that ball. -/
theorem exists_fixedPoint_PhiC {cχ m Λ : ℝ} (hχ : ‖d.base.chi‖ ≤ cχ) (hV : ‖d.base.V‖ ≤ m)
    (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ) (hsmall : ck d.base.k * Λ * cχ * m ^ 2 ≤ 1 / 192) :
    ∃ a : VC, ‖a‖ ≤ 48 * ck d.base.k * Λ * m ^ 3 ∧ PhiC d a = a := by
  set r := 48 * ck d.base.k * Λ * m ^ 3 with hr
  have hck := ck_pos d.base.k
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hV
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hx 0 0 0 0)
  have hr0 : 0 ≤ r := by positivity
  have hcr : cχ * r ≤ m / 4 := by
    have : cχ * r = 48 * (ck d.base.k * Λ * cχ * m ^ 2) * m := by rw [hr]; ring
    rw [this]; nlinarith
  have hB : ∀ a : VC, ‖a‖ ≤ r → ‖UK d.base a‖ ≤ 5 / 4 * m := fun a ha =>
    (norm_UK_le hχ hV a).trans (by nlinarith)
  set s : Set VC := Metric.closedBall 0 r
  have hsf : Set.MapsTo (PhiC d) s s := by
    intro a ha
    simp only [s, Metric.mem_closedBall, dist_zero_right] at ha ⊢
    refine (norm_PhiC_le hx (hB a ha)).trans ?_
    rw [hr]
    have : (5 / 4 * m) ^ 3 = 125 / 64 * m ^ 3 := by ring
    rw [this]
    nlinarith [pow_nonneg hm0 3, mul_nonneg hck.le hΛ]
  have hK : 72 * ck d.base.k * Λ * cχ * (5 / 4 * m) ^ 2 ≤ 75 / 128 := by
    have : 72 * ck d.base.k * Λ * cχ * (5 / 4 * m) ^ 2 =
        112.5 * (ck d.base.k * Λ * cχ * m ^ 2) := by ring
    rw [this]; linarith
  have hcon : ContractingWith (75 / 128 : NNReal) (hsf.restrict (PhiC d) s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx' : ‖(x : VC)‖ ≤ r := by
      have := x.2; simp only [s, Metric.mem_closedBall, dist_zero_right] at this; exact this
    have hy' : ‖(y : VC)‖ ≤ r := by
      have := y.2; simp only [s, Metric.mem_closedBall, dist_zero_right] at this; exact this
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_ofNat]
    calc ‖PhiC d x - PhiC d y‖
        ≤ 72 * ck d.base.k * Λ * cχ * (5 / 4 * m) ^ 2 * ‖(x : VC) - y‖ :=
          norm_PhiC_sub_le hx hχ (hB x hx') (hB y hy')
      _ ≤ 75 / 128 * ‖(x : VC) - y‖ := by gcongr
  have h0s : (0 : VC) ∈ s := Metric.mem_closedBall_self hr0
  obtain ⟨a, has, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    h0s (edist_ne_top _ _)
  refine ⟨a, ?_, hfix⟩
  simpa only [s, Metric.mem_closedBall, dist_zero_right] using has

/-! ### The link: from the fixed point to a field -/

section link

variable (d : KFwdData)

/-- At `a = −L⁻¹ RV F`, `Σₘ L(n)ₗₘ ŵₘ(n) = −(RV F)ₗ(n)/(1+|n|₁)²`. -/
lemma Lsym_sum_of_eq {a F : VC} (h : a = -LinvV d (RV F)) (n : Z3) (l : Fin 3) :
    ∑ m, (Lsym d.k n l m : ℂ) * uw2 (a m) n = -uw2 (RV F l) n := by
  have hm : ∀ m, a m n = -∑ p, (Linv d.k n m p : ℂ) * RV F p n := fun m => by
    conv_lhs => rw [h]
    simp only [PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, LinvV_apply]
  simp only [uw2_apply, hm]
  have h0 := Lsym_mul_Linv_C d n l 0
  have h1 := Lsym_mul_Linv_C d n l 1
  have h2 := Lsym_mul_Linv_C d n l 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  have hw : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  field_simp
  fin_cases l <;> simp at h0 h1 h2 ⊢ <;>
    linear_combination (-RV F 0 n) * h0 + (-RV F 1 n) * h1 + (-RV F 2 n) * h2

/-- **The PDE for the correction, coefficient form**, for any right-hand side `F`. -/
theorem curlG_curlG_wfunK_of_eq {a F : VC} (h : a = -LinvV d (RV F)) {aK : ℝ} (haK : 0 < aK)
    (l : Fin 3) (hF : ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (F l) x = 0) {z : R3} (hz : z ∈ cubeQ) :
    curlG (curlG (wfunK a)) z l - ((d.k ^ 2 : ℝ) : ℂ) * wfunK a z l = -fn2 (F l) z := by
  rw [curlG_curlG_wfunK]
  simp_rw [Lsym_sum_of_eq d h]
  have : (fun n => -uw2 (RV F l) n) = ⇑(-uw2 (RV F l)) := by
    ext n; simp
  rw [this, serF_neg, ← fn2, RV_apply, fn2_Rm_of_vanish haK l _ hF hz]

end link

/-- Representation of the data on `[−π, π]³`: `χ = 0` off `K`, `Σ χ̂ᵢⱼₖₗ e^{in·x} = χᵢⱼₖₗ`,
`Σ (cutoff)^ e^{in·x} = 1` on `K`, `Σ V̂ⱼ e^{in·x} = vⱼ` on `K`. -/
structure CRep (aK : ℝ) (χ : Tens4) (v : VF) (d : CFwdData) : Prop where
  chi_zero : ∀ x, x ∉ cubeK aK → ∀ i j k l, χ x i j k l = 0
  xt_rep : ∀ x ∈ boxB, ∀ i j k l, fn2 (d.xt i j k l) x = χ x i j k l
  cut_one : ∀ x ∈ cubeK aK, fn2 d.base.chi x = 1
  V_rep : ∀ x ∈ cubeK aK, ∀ j, fn2 (d.base.V j) x = v x j

lemma fn2_zero (z : R3) : fn2 0 z = 0 := by
  have := fn2_smul 0 (0 : L1 Z3) z
  rw [zero_smul, zero_mul] at this
  exact this

lemma fn2_sum {ι : Type*} (s : Finset ι) (f : ι → L1 Z3) (z : R3) :
    fn2 (∑ i ∈ s, f i) z = ∑ i ∈ s, fn2 (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fn2_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fn2_add, ih]

lemma fn2_FC (a : VC) (l : Fin 3) (z : R3) :
    fn2 (FC d a l) z = ∑ j, ∑ k, ∑ m, fn2 (d.xt l j k m) z *
      (fn2 (UK d.base a j) z * conj (fn2 (UK d.base a k) z) * fn2 (UK d.base a m) z) := by
  simp only [FC_apply, fn2_sum, cubC, fn2_cvw2, fn2_conjL]

/-- On `[−π, π]³`, the tensor term of the series is `P(u)` with `u = v + w`. -/
theorem fn2_FC_eq {aK : ℝ} {χ : Tens4} {v : VF} {d : CFwdData} (hr : CRep aK χ v d) (a : VC)
    (l : Fin 3) {z : R3} (hz : z ∈ boxB) :
    fn2 (FC d a l) z = polT χ z (v z + wfunK a z) l := by
  rw [fn2_FC]
  by_cases hK : z ∈ cubeK aK
  · have hu : ∀ j, fn2 (UK d.base a j) z = (v z + wfunK a z) j := fun j => by
      rw [fn2_UK, hr.V_rep z hK, hr.cut_one z hK, one_mul]; rfl
    simp only [hu, hr.xt_rep z hz, polT]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    ring
  · simp [hr.xt_rep z hz, hr.chi_zero z hK, polT]

/-- **The χ⁽³⁾ equation on `Q`** for `u = v + w`, `w` from a fixed point of `Φ`. -/
theorem chi3_eq_of_fixed {aK : ℝ} (haK : 0 < aK) {χ : Tens4} {v : VF} {d : CFwdData}
    (hr : CRep aK χ v d) (hv : IsMaxData d.base.k v) {a : VC} (hfix : PhiC d a = a) {z : R3}
    (hz : z ∈ cubeQ) :
    curlW (curlW (v + wfunK a)) z - ((d.base.k ^ 2 : ℝ) : ℂ) • (v + wfunK a) z +
      polT χ z ((v + wfunK a) z) = 0 := by
  rw [curlW_curlW_eq _ hz, curlG_curlG_add (hv.1.of_le (by norm_num)) (contDiff_wfunK a)]
  have hF : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (FC d a l) x = 0 := fun l x hx hK => by
    rw [fn2_FC_eq hr a l hx]; simp [polT, hr.chi_zero x hK]
  funext l
  have h1 := congrFun (hv.2 z) l
  have h2 := curlG_curlG_wfunK_of_eq d.base hfix.symm haK l (hF l) hz
  rw [fn2_FC_eq hr a l (mem_boxB_of_mem_cubeQ hz)] at h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
  linear_combination h1 + h2

/-- **Prop. F_C, conditional on the Fourier representation.** If the data coefficients
represent `χ`, the cutoff and `χv` on `[−π, π]³` (`CRep`), `‖χ̂_cut‖ ≤ c_χ`, `‖V̂‖ ≤ m`,
`‖χ̂ᵢⱼₖₗ‖ ≤ Λ`, `c_k Λ c_χ m² ≤ 1/192` and `48 c_k Λ m³ ≤ r₀`, then there is a small solution
`u = v + w` in the frozen statement's sense. -/
theorem exists_isSmallSolC_of_rep {aK : ℝ} (haK : 0 < aK) {χ : Tens4} {v : VF}
    {d : CFwdData} (hr : CRep aK χ v d) (hv : IsMaxData d.base.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.base.chi‖ ≤ cχ) (hV : ‖d.base.V‖ ≤ m) (hx : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ)
    (hsmall : ck d.base.k * Λ * cχ * m ^ 2 ≤ 1 / 192) (hr₀ : 48 * ck d.base.k * Λ * m ^ 3 ≤ r₀) :
    ∃ u, IsSmallSolT χ d.base.k r₀ v u := by
  obtain ⟨a, ha, hfix⟩ := exists_fixedPoint_PhiC d hχ hV hx hsmall
  have hpec : IsPEC a := hfix ▸ isPEC_PhiC d a
  refine ⟨v + wfunK a, ((hv.1.of_le (by norm_num)).add (contDiff_wfunK a)).contDiffOn,
    fun x hx => chi3_eq_of_fixed haK hr hv hfix hx, fun x _ i hi j hij => ?_, ?_⟩
  · simp [wfunK_eq_zero_of_face hpec hij hi]
  · have e : (fun x => (v + wfunK a) x - v x) = wfunK a := by
      funext x; simp
    rw [e]
    exact w2PNormLe_mono (w2PNormLe_wfunK hpec) (ha.trans hr₀)

/-! ### The data of the contraction from the class (Lemma W, entry by entry) -/

/-- **The data of the contraction** for `χ ∈ TClass a M` and `C⁴` data: `CRep` with `aK = a`,
cutoff and `χv` as for Theorem K, and `‖χ̂ᵢⱼₖₗ‖ ≤ 16 C_W |M|` for every entry. -/
theorem exists_cFwdData {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {χ : Tens4}
    (hχ : TClass a M χ) {k : ℝ} (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {v : VF}
    (hv : ContDiff ℝ 4 v) :
    ∃ d : CFwdData, d.base.k = k ∧ CRep a χ v d ∧ ‖d.base.chi‖ ≤ chiSizeK a ∧
      ‖d.base.V‖ ≤ dataSizeK a v ∧ ∀ i j k l, ‖d.xt i j k l‖ ≤ 16 * CW * |M| := by
  obtain ⟨b, hbk, hbr, hbχ, hbV, -⟩ := exists_kFwdData ha ha2 (kClass_zero a M) hk hk2 hv
  have hx : ∀ i j k l, ∃ c : L1 Z3, (∀ x ∈ boxB, fn2 c x = χ x i j k l) ∧
      ‖c‖ ≤ 16 * CW * |M| := fun i j k l => by
    obtain ⟨c, hc, hcn⟩ := exists_wienerRepW2 ha (hχ.2 i j k l).1 (hχ.2 i j k l).2.1
    exact ⟨c, hc, hcn.trans (wSize2_le_of_kClass (hχ.2 i j k l))⟩
  choose xt hxr hxn using hx
  refine ⟨⟨b, xt⟩, hbk, ⟨fun x hx i j k l => ?_, fun x hx i j k l => hxr i j k l x hx,
    hbr.chi_one, hbr.V_rep⟩, hbχ, hbV, hxn⟩
  exact image_eq_zero_of_notMem_tsupport (f := fun y => χ y i j k l) fun h =>
    hx ((hχ.2 i j k l).2.1 h)

/-- **Prop. F_C (forward problem), Wiener form.** For `χ ∈ TClass a M`, `k > 0` with
`k² ∈ ℤ + ½`, and `C⁴` Maxwell data `v` with
`c_k (16 C_W |M|) C_χ m(v)² ≤ 1/192` and `48 c_k (16 C_W |M|) m(v)³ ≤ r₀`, there is a small
solution. -/
theorem exists_isSmallSolC_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {χ : Tens4}
    (hχ : TClass a M χ) {k : ℝ} (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {v : VF}
    (hv : IsMaxData k v) {r₀ : ℝ}
    (hsmall : ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2 ≤ 1 / 192)
    (hr₀ : 48 * ck k * (16 * CW * |M|) * dataSizeK a v ^ 3 ≤ r₀) :
    ∃ u, IsSmallSolT χ k r₀ v u := by
  obtain ⟨d, hdk, hr, hcut, hV, hxn⟩ := exists_cFwdData ha ha2 hχ hk hk2 hv.1
  subst hdk
  exact exists_isSmallSolC_of_rep ha hr hv hcut hV hxn hsmall hr₀

/-- **Prop. F_C for `C⁴` data, explicit radius.** With `C_d` from Theorem K
(`exists_dataSizeK_le`) and `Λ = 16 C_W |M|`: for every `ρ ≥ 0` with
`c_k Λ C_χ (C_d ρ)² ≤ 1/192`, every `χ ∈ TClass a M` and every Maxwell datum `v` with
`‖v‖_{C⁴(Q̄)} ≤ ρ` there is a small solution with `‖u − v‖_{W²,𝒫} ≤ 48 c_k Λ (C_d ρ)³`. -/
theorem exists_isSmallSolC_C4_radius {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 ≤ 1 / 192 →
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∃ u, IsSmallSolT χ k (48 * ck k * (16 * CW * |M|) * (Cd * ρ) ^ 3) v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  refine ⟨Cd, hCd0, fun ρ hρ hsm χ hχ v hv hvρ => ?_⟩
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  have hL : 0 ≤ ck k * (16 * CW * |M|) := by
    have := CW_nonneg; have := ck_pos k; positivity
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine exists_isSmallSolC_wiener ha ha2 hχ hk hk2 hv ?_ ?_
  · calc ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2
        ≤ ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 := by gcongr
      _ ≤ 1 / 192 := hsm
  · have : 48 * ck k * (16 * CW * |M|) = 48 * (ck k * (16 * CW * |M|)) := by ring
    rw [this]
    gcongr

/-- **Prop. F_C for `C⁴` data.** For `0 < a < π/2`, `M`, `k > 0` with `k² ∈ ℤ + ½` and `r₀ > 0`
there is `ρ₁ > 0` such that every `χ ∈ TClass a M` and every Maxwell datum `v` with
`‖v‖_{C⁴(Q̄)} ≤ ρ₁` have a small solution in the sense of `IsSmallSolT`. -/
theorem exists_isSmallSolC {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v →
      C4LeV v ρ₁ → ∃ u, IsSmallSolT χ k r₀ v u := by
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolC_C4_radius ha ha2 M hk hk2
  set L := ck k * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; have := ck_pos k; positivity
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  set K1 := 192 * L * chiSizeK a * Cd ^ 2
  set K2 := 48 * L * Cd ^ 3
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (r₀ / (K2 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ₁ ≤ r₀ / (K2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, hρ0, fun χ hχ v hv hvρ => ?_⟩
  have hsm : L * chiSizeK a * (Cd * ρ₁) ^ 2 ≤ 1 / 192 := by
    have h1 : K1 * ρ₁ ≤ 1 := by
      calc K1 * ρ₁ ≤ K1 * (1 / (K1 + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 : ρ₁ ^ 2 ≤ ρ₁ := by nlinarith
    have : L * chiSizeK a * (Cd * ρ₁) ^ 2 = K1 * ρ₁ ^ 2 / 192 := by ring
    rw [this]
    have : K1 * ρ₁ ^ 2 ≤ K1 * ρ₁ := mul_le_mul_of_nonneg_left h2 hK1
    linarith
  obtain ⟨u, hu⟩ := hC ρ₁ hρ0.le hsm χ hχ v hv hvρ
  refine ⟨u, hu.1, hu.2.1, hu.2.2.1, w2PNormLe_mono hu.2.2.2 ?_⟩
  have h3 : ρ₁ ^ 3 ≤ ρ₁ := by nlinarith [pow_le_one₀ hρ0.le hρ1 (n := 2)]
  calc 48 * ck k * (16 * CW * |M|) * (Cd * ρ₁) ^ 3 = K2 * ρ₁ ^ 3 := by ring
    _ ≤ K2 * ρ₁ := mul_le_mul_of_nonneg_left h3 hK2
    _ ≤ K2 * (r₀ / (K2 + 1)) := by gcongr
    _ ≤ r₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D
