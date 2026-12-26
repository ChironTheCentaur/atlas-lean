/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradWiener3D

/-!
# Forward problem, part 4: Prop F for the frozen class

Rung R1 of `quadgrad-stab-3d`. For coefficients in the frozen class `QGClass a M` (`C²` entries
supported in `K = [a, π−a]³` with `‖Δf‖_{L²} ≤ M`) and entire harmonic data `v`, the equation
`−Δu + ⟨A∇u,∇u⟩ + qu² = 0` in `Q = (0,π)³`, `u = v` on `∂Q`, has a solution with `u − v` small
in the space `X`, as soon as the data are small **in the Wiener sizes `M(v)` of `χv` and `χ∂ⱼv`**
(`χ` a fixed bump, `= 1` on `K`). This file measures the data by `M(v)`, as the paper does; the
step `M(v) ≤ C ‖v‖_{C³(Q̄)}` is separate.

Status of the result: possibly new, medium confidence (see `QuadGradStability3D`).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### The cutoff `χ` -/

/-- The centre `(π/2, π/2, π/2)`. -/
def cQ : R3 := fun _ => π / 2

lemma cubeK_eq_closedBall {a : ℝ} (ha : a ≤ π / 2) : cubeK a = Metric.closedBall cQ (π / 2 - a) := by
  rw [closedBall_pi _ (by linarith), cubeK]
  congr 1; funext i
  rw [Real.closedBall_eq_Icc, cQ]
  congr 1 <;> ring

lemma cubeK_mono {a b : ℝ} (h : a ≤ b) : cubeK b ⊆ cubeK a := fun x hx i _ => by
  have := hx i (mem_univ i)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The bump `χ`, `= 1` on `cubeK a`, supported in `cubeK (a/2)`. -/
def chiBump {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) : ContDiffBump cQ :=
  ⟨π / 2 - a, π / 2 - a / 2, by linarith, by linarith⟩

/-- `χ` as a function (zero outside `0 < a < π/2`). -/
def chiB (a : ℝ) : R3 → ℝ :=
  if h : 0 < a ∧ a < π / 2 then ⇑(chiBump h.1 h.2) else 0

lemma chiB_eq {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) : chiB a = ⇑(chiBump ha ha2) := by
  rw [chiB, dif_pos ⟨ha, ha2⟩]

lemma chiB_one {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {x : R3} (hx : x ∈ cubeK a) :
    chiB a x = 1 := by
  rw [chiB_eq ha ha2]
  refine (chiBump ha ha2).one_of_mem_closedBall ?_
  change x ∈ Metric.closedBall cQ (π / 2 - a)
  rwa [← cubeK_eq_closedBall ha2.le]

lemma contDiff_chiB {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {n : ℕ∞} : ContDiff ℝ n (chiB a) := by
  rw [chiB_eq ha ha2]; exact (chiBump ha ha2).contDiff

lemma tsupport_chiB {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) : tsupport (chiB a) ⊆ cubeK (a / 2) := by
  rw [chiB_eq ha ha2, (chiBump ha ha2).tsupport_eq, cubeK_eq_closedBall (by linarith)]
  simp [chiBump]

/-! ### Data functions and their Wiener sizes -/

/-- The localized data: `χv` (`n = 0`) and `χ ∂ⱼ v` (`n = j+1`). -/
def dataFun (χ v : R3 → ℝ) (n : Fin 4) : R3 → ℝ :=
  Fin.cases (fun x => χ x * v x) (fun j x => χ x * pd j v x) n

/-- The size `C_χ = C_W ‖Δχ‖_{L²}` of the cutoff. -/
def chiSize (a : ℝ) : ℝ := CW * √(∫ x, lap (chiB a) x ^ 2)

/-- The data size `M(v) = C_W Σₙ ‖Δ(χ vₙ)‖_{L²}` (`v₀ = v`, `vⱼ₊₁ = ∂ⱼ v`). -/
def dataSize (a : ℝ) (v : R3 → ℝ) : ℝ := CW * ∑ n, √(∫ x, lap (dataFun (chiB a) v n) x ^ 2)

lemma CW_nonneg : 0 ≤ CW := by unfold CW; positivity

lemma contDiff_dataFun {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {v : R3 → ℝ} (hv : ContDiff ℝ 3 v)
    (n : Fin 4) : ContDiff ℝ 2 (dataFun (chiB a) v n) := by
  cases n using Fin.cases with
  | zero => exact (contDiff_chiB ha ha2).mul (hv.of_le (by norm_num))
  | succ j => exact (contDiff_chiB ha ha2).mul (contDiff_pd (n := 2) hv j)

lemma tsupport_dataFun {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (v : R3 → ℝ) (n : Fin 4) :
    tsupport (dataFun (chiB a) v n) ⊆ cubeK (a / 2) := by
  refine (?_ : tsupport (dataFun (chiB a) v n) ⊆ tsupport (chiB a)).trans (tsupport_chiB ha ha2)
  cases n using Fin.cases with
  | zero => exact tsupport_mul_subset_left
  | succ j => exact tsupport_mul_subset_left

lemma sqrt_le_abs_of_le_sq {x M : ℝ} (h : x ≤ M ^ 2) : √x ≤ |M| := by
  calc √x ≤ √(M ^ 2) := Real.sqrt_le_sqrt h
    _ = |M| := Real.sqrt_sq_eq_abs M

/-! ### Prop F -/

/-- **Prop F (forward problem), Wiener form.** For coefficients in the frozen class and entire
harmonic data `v` that is small in the Wiener size `M(v) = dataSize a v` (paper's `M(v)`), with
`64 · 10 C_W |M| · C_χ · M(v) ≤ 1` and `32 · 10 C_W |M| · M(v)² ≤ r₀`, there is a small solution:
`u ∈ C²(Q̄)`, `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` in `Q`, `u = v` on `∂Q`, `‖u − v‖_X ≤ r₀`. -/
theorem exists_isSmallSol_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {P : QGCoeff}
    (hP : QGClass a M P) {v : R3 → ℝ} (hv : ContDiff ℝ 3 v) (hharm : ∀ x, lap v x = 0)
    {r₀ : ℝ} (hsmall : 64 * (10 * CW * |M|) * chiSize a * dataSize a v ≤ 1)
    (hr₀ : 32 * (10 * CW * |M|) * dataSize a v ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u := by
  obtain ⟨-, hA, hq⟩ := hP
  have ha' : 0 < a / 2 := by linarith
  have hsub : cubeK a ⊆ cubeK (a / 2) := cubeK_mono (by linarith)
  -- coefficients of the cutoff
  obtain ⟨cχ, hχR, hχrep, hχn⟩ := exists_wienerRep ha' (contDiff_chiB ha ha2 (n := 2))
    (tsupport_chiB ha ha2)
  -- coefficients of `A` and `q`
  have hAw := fun i j => exists_wienerRep ha' (hA i j).1 ((hA i j).2.1.trans hsub)
  choose α hαR hαrep hαn using hAw
  obtain ⟨κ, hκR, hκrep, hκn⟩ := exists_wienerRep ha' hq.1 (hq.2.1.trans hsub)
  -- coefficients of the data
  have hVw := fun n => exists_wienerRep ha' (contDiff_dataFun ha ha2 hv n)
    (tsupport_dataFun ha ha2 v n)
  choose V hVR hVrep hVn using hVw
  set d : FwdData := ⟨cχ, α, κ, V⟩
  have hrep : FourierRep a P v (chiB a) d :=
    { chi_one := fun x hx => chiB_one ha ha2 hx
      A_zero := fun i j x hx => image_eq_zero_of_notMem_tsupport fun h => hx ((hA i j).2.1 h)
      q_zero := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hq.2.1 h)
      rep_chi := hχrep
      rep_A := hαrep
      rep_q := hκrep
      rep_V0 := fun x hx => by
        rw [hVrep 0 x hx]; simp [dataFun]
      rep_V := fun j x hx => by
        rw [hVrep j.succ x hx]; simp [dataFun] }
  have hreal : d.IsReal := ⟨hχR, hαR, hκR, hVR⟩
  -- the sizes
  have hMA : ∀ i j, ‖α i j‖ ≤ CW * |M| := fun i j =>
    (hαn i j).trans (mul_le_mul_of_nonneg_left (sqrt_le_abs_of_le_sq (hA i j).2.2) CW_nonneg)
  have hMq : ‖κ‖ ≤ CW * |M| :=
    hκn.trans (mul_le_mul_of_nonneg_left (sqrt_le_abs_of_le_sq hq.2.2) CW_nonneg)
  have hLam : LamOf d ≤ 10 * CW * |M| := by
    have h1 : ∑ i, ∑ j, ‖α i j‖ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, CW * |M| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hMA i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    change (∑ i, ∑ j, ‖α i j‖) + ‖κ‖ ≤ _
    push_cast at h1
    linarith
  have hVs : ∀ n, ‖V n‖ ≤ dataSize a v := fun n => (hVn n).trans (by
    rw [dataSize]
    refine mul_le_mul_of_nonneg_left ?_ CW_nonneg
    exact Finset.single_le_sum (f := fun n => √(∫ x, lap (dataFun (chiB a) v n) x ^ 2))
      (fun n _ => Real.sqrt_nonneg _) (Finset.mem_univ n))
  have hcχ0 : 0 ≤ chiSize a := mul_nonneg CW_nonneg (Real.sqrt_nonneg _)
  have hm0 : 0 ≤ dataSize a v := (norm_nonneg _).trans (hVs 0)
  refine exists_isSmallSol_of_rep ha hrep hreal hv hharm (cχ := chiSize a) (m := dataSize a v)
    hχn hVs ?_ ?_
  · calc 64 * LamOf d * chiSize a * dataSize a v
        ≤ 64 * (10 * CW * |M|) * chiSize a * dataSize a v := by gcongr
      _ ≤ 1 := hsmall
  · calc 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * (10 * CW * |M|) * dataSize a v ^ 2 := by gcongr
      _ ≤ r₀ := hr₀

end MathlibExt.Analysis.Scattering.QuadGradForward3D
