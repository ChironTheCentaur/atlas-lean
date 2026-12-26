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

lemma cubeK_eq_closedBall {a : ℝ} (ha : a ≤ π / 2) :
    cubeK a = Metric.closedBall cQ (π / 2 - a) := by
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
  rw [chiB, dite_eq_left_of_eq_true (eq_true ⟨ha, ha2⟩)]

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

/-- The data coefficients for the contraction: Wiener representations of `χ`, `Aᵢⱼ`, `q`, `χv`,
`χ∂ⱼv`, with their sizes. -/
theorem exists_fwdData {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {P : QGCoeff}
    (hP : QGClass a M P) {v : R3 → ℝ} (hv : ContDiff ℝ 3 v) :
    ∃ d : FwdData, FourierRep a P v (chiB a) d ∧ d.IsReal ∧ ‖d.chi‖ ≤ chiSize a ∧
      (∀ n, ‖d.V n‖ ≤ dataSize a v) ∧ LamOf d ≤ 10 * CW * |M| := by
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
  exact ⟨d, hrep, hreal, hχn, hVs, hLam⟩

/-- **Prop F (forward problem), Wiener form.** For coefficients in the frozen class and entire
harmonic data `v` that is small in the Wiener size `M(v) = dataSize a v` (paper's `M(v)`), with
`64 · 10 C_W |M| · C_χ · M(v) ≤ 1` and `32 · 10 C_W |M| · M(v)² ≤ r₀`, there is a small solution:
`u ∈ C²(Q̄)`, `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` in `Q`, `u = v` on `∂Q`, `‖u − v‖_X ≤ r₀`. -/
theorem exists_isSmallSol_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {P : QGCoeff}
    (hP : QGClass a M P) {v : R3 → ℝ} (hv : ContDiff ℝ 3 v) (hharm : ∀ x, lap v x = 0)
    {r₀ : ℝ} (hsmall : 64 * (10 * CW * |M|) * chiSize a * dataSize a v ≤ 1)
    (hr₀ : 32 * (10 * CW * |M|) * dataSize a v ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u := by
  obtain ⟨d, hrep, hreal, hχn, hVs, hLam⟩ := exists_fwdData ha ha2 hP hv
  have hcχ0 : 0 ≤ chiSize a := mul_nonneg CW_nonneg (Real.sqrt_nonneg _)
  have hm0 : 0 ≤ dataSize a v := (norm_nonneg _).trans (hVs 0)
  refine exists_isSmallSol_of_rep ha hrep hreal hv hharm (cχ := chiSize a) (m := dataSize a v)
    hχn hVs ?_ ?_
  · calc 64 * LamOf d * chiSize a * dataSize a v
        ≤ 64 * (10 * CW * |M|) * chiSize a * dataSize a v := by gcongr
      _ ≤ 1 := hsmall
  · calc 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * (10 * CW * |M|) * dataSize a v ^ 2 := by gcongr
      _ ≤ r₀ := hr₀


/-! ### From `‖v‖_{C³(Q̄)}` to the Wiener size -/

lemma norm_single_one (i : Fin 3) : ‖(Pi.single i (1 : ℝ) : R3)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

lemma norm_apply_single_le (i : Fin 3) :
    ‖ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : R3)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  calc ‖φ (Pi.single i 1)‖ ≤ ‖φ‖ * ‖(Pi.single i (1 : ℝ) : R3)‖ := φ.le_opNorm _
    _ = 1 * ‖φ‖ := by rw [norm_single_one]; ring

/-- `‖Dⁿ(∂ᵢF)(x)‖ ≤ ‖Dⁿ⁺¹F(x)‖`. -/
lemma norm_iteratedFDeriv_pd_le {n : ℕ} {F : R3 → ℝ} (hF : ContDiff ℝ (n + 1) F) (i : Fin 3)
    (x : R3) : ‖iteratedFDeriv ℝ n (pd i F) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F x‖ := by
  have e : pd i F = ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : R3) ∘ fderiv ℝ F := rfl
  rw [e, ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
    ((hF.fderiv_right (m := n) le_rfl).contDiffAt) le_rfl).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_apply_single_le i) (norm_nonneg _)).trans
    (by rw [one_mul])

/-- `|Δh(x)| ≤ 3 ‖D²h(x)‖`. -/
lemma abs_lap_le {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (x : R3) :
    |lap h x| ≤ 3 * ‖iteratedFDeriv ℝ 2 h x‖ := by
  have hi : ∀ i, |pd i (pd i h) x| ≤ ‖iteratedFDeriv ℝ 2 h x‖ := fun i => by
    calc |pd i (pd i h) x| = ‖fderiv ℝ (pd i h) x (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (pd i h) x‖ * ‖(Pi.single i (1 : ℝ) : R3)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (pd i h) x‖ := by
        rw [norm_single_one, mul_one, norm_iteratedFDeriv_one]
      _ ≤ _ := norm_iteratedFDeriv_pd_le (n := 1) hh i x
  calc |lap h x| ≤ ∑ i, |pd i (pd i h) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 h x‖ := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp

lemma cubeK_half_subset_cubeQc {a : ℝ} (ha : 0 < a) : cubeK (a / 2) ⊆ cubeQc := fun x hx i _ => by
  have := hx i (mem_univ i)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- `∫ g² ≤ B² (2π)³` for `|g| ≤ B` supported in `[−π, π]³`. -/
lemma integral_sq_le_of_abs_le {g : R3 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupp : tsupport g ⊆ boxB) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    ∫ x, g x ^ 2 ≤ B ^ 2 * (2 * π) ^ 3 := by
  have hint : MeasureTheory.Integrable fun x => g x ^ 2 :=
    (show Continuous ((fun t : ℝ => t ^ 2) ∘ g) by fun_prop).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  have hfin : MeasureTheory.volume boxB ≠ ⊤ := by
    rw [boxB, Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hind : MeasureTheory.Integrable (boxB.indicator fun _ => B ^ 2) :=
    (MeasureTheory.integrableOn_const hfin).integrable_indicator measurableSet_boxB
  calc ∫ x, g x ^ 2 ≤ ∫ x, boxB.indicator (fun _ => B ^ 2) x := by
        refine MeasureTheory.integral_mono hint hind fun x => ?_
        by_cases hx : x ∈ boxB
        · simp only [Set.indicator_of_mem hx]
          have := hB x
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)]
    _ = _ := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_boxB, volume_real_boxB,
          smul_eq_mul, mul_comm]

/-- `M(v) ≤ C ‖v‖_{C³(Q̄)}`: the Wiener data size is controlled by the `C³` size on `Q̄`. -/
theorem exists_dataSize_le {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : R3 → ℝ, ∀ ρ : ℝ, ContDiff ℝ 3 v → C3Le v ρ → dataSize a v ≤ C * ρ := by
  have hχ := contDiff_chiB ha ha2 (n := ⊤)
  have hχc : HasCompactSupport (chiB a) :=
    hasCompactSupport_of_cubeK (tsupport_chiB ha ha2)
  have hb : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ C := fun k =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv k)
  choose Bk hBk using hb
  set Bχ := |Bk 0| + |Bk 1| + |Bk 2|
  have hBχ : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ Bχ := by
    intro k hk x
    have e0 := le_abs_self (Bk 0); have e1 := le_abs_self (Bk 1); have e2 := le_abs_self (Bk 2)
    have n0 := abs_nonneg (Bk 0); have n1 := abs_nonneg (Bk 1); have n2 := abs_nonneg (Bk 2)
    interval_cases k
    · exact (hBk 0 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 1 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 2 x).trans (by simp only [Bχ]; linarith)
  have hBχ0 : 0 ≤ Bχ := by positivity
  refine ⟨CW * 4 * (12 * Bχ * √((2 * π) ^ 3)), by have := CW_nonneg; positivity, ?_⟩
  intro v ρ hv hρ
  have hρ0 : 0 ≤ ρ := by
    have := hρ (fun _ => 0) (fun i _ => ⟨le_rfl, Real.pi_pos.le⟩) 0 (by norm_num)
    exact (norm_nonneg _).trans this
  -- pointwise bound on `Δ(χ g)` for `g = v` or `∂ⱼ v`
  have key : ∀ g : R3 → ℝ, ContDiff ℝ 2 g →
      (∀ k ≤ 2, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ) →
      ∀ x, |lap (fun y => chiB a y * g y) x| ≤ 12 * Bχ * ρ := by
    intro g hg hgb x
    by_cases hx : x ∈ cubeQc
    · have hχ2 : ContDiff ℝ 2 (chiB a) := contDiff_chiB ha ha2
      refine (abs_lap_le (hχ2.mul hg) x).trans ?_
      have hm := norm_iteratedFDeriv_mul_le hχ2 hg x (n := 2) le_rfl
      have hs : ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiB a) x‖ *
          ‖iteratedFDeriv ℝ (2 - i) g x‖ ≤ 4 * (Bχ * ρ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
          Nat.cast_one, Nat.cast_ofNat, one_mul]
        have h0 := hBχ 0 (by norm_num) x; have h1 := hBχ 1 (by norm_num) x
        have h2 := hBχ 2 (by norm_num) x
        have g0 := hgb 0 (by norm_num) x hx; have g1 := hgb 1 (by norm_num) x hx
        have g2 := hgb 2 (by norm_num) x hx
        have := mul_le_mul h0 g2 (norm_nonneg _) hBχ0
        have := mul_le_mul h1 g1 (norm_nonneg _) hBχ0
        have := mul_le_mul h2 g0 (norm_nonneg _) hBχ0
        nlinarith
      linarith
    · have : x ∉ tsupport (fun y => chiB a y * g y) := fun h =>
        hx (cubeK_half_subset_cubeQc ha (tsupport_chiB ha ha2 (tsupport_mul_subset_left h)))
      rw [image_eq_zero_of_notMem_tsupport fun h => this (tsupport_lap_subset _ h), abs_zero]
      positivity
  have hn : ∀ n, √(∫ x, lap (dataFun (chiB a) v n) x ^ 2) ≤ 12 * Bχ * ρ * √((2 * π) ^ 3) := by
    intro n
    have hcd := contDiff_dataFun ha ha2 hv n
    have hsupp := tsupport_dataFun ha ha2 v n
    have hls : tsupport (lap (dataFun (chiB a) v n)) ⊆ boxB :=
      (tsupport_lap_subset _).trans (hsupp.trans (cubeK_subset_boxB (by linarith)))
    have hlc : HasCompactSupport (lap (dataFun (chiB a) v n)) :=
      (hasCompactSupport_of_cubeK hsupp).mono' ((subset_tsupport _).trans (tsupport_lap_subset _))
    have hpt : ∀ x, |lap (dataFun (chiB a) v n) x| ≤ 12 * Bχ * ρ := by
      cases n using Fin.cases with
      | zero =>
        exact key v (hv.of_le (by norm_num)) fun k hk x hx => hρ x hx k (by omega)
      | succ j =>
        refine key (pd j v) (contDiff_pd (n := 2) hv j) fun k hk x hx => ?_
        exact (norm_iteratedFDeriv_pd_le (n := k)
          (hv.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3)))
          j x).trans (hρ x hx (k + 1) (by omega))
    have hI := integral_sq_le_of_abs_le (continuous_lap_of_contDiff hcd) hlc hls hpt
    calc √(∫ x, lap (dataFun (chiB a) v n) x ^ 2) ≤ √((12 * Bχ * ρ) ^ 2 * (2 * π) ^ 3) :=
          Real.sqrt_le_sqrt hI
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [dataSize]
  calc CW * ∑ n, √(∫ x, lap (dataFun (chiB a) v n) x ^ 2)
      ≤ CW * ∑ _n : Fin 4, 12 * Bχ * ρ * √((2 * π) ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hn n) CW_nonneg
    _ = _ := by simp; ring

/-- **Prop F (forward problem) for the frozen class and `C³` data.** For `0 < a < π/2`, `M`, and
`r₀ > 0` there is `ρ₁ > 0` such that for every `P ∈ QGClass a M` and every entire harmonic `v`
with `‖v‖_{C³(Q̄)} ≤ ρ₁` there is a small solution: `u ∈ C²(Q̄)`, `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` in
`Q`, `u = v` on `∂Q`, `‖u − v‖_X ≤ r₀`. -/
theorem exists_isSmallSol_C3 {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ P : QGCoeff, QGClass a M P → ∀ v : R3 → ℝ, IsEntireHarmonic v →
      C3Le v ρ₁ → ∃ u, IsSmallSol P r₀ v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSize_le ha ha2
  set L := 10 * CW * |M|
  have hL0 : 0 ≤ L := by have := CW_nonneg; positivity
  have hcχ0 : 0 ≤ chiSize a := mul_nonneg CW_nonneg (Real.sqrt_nonneg _)
  set K1 := 64 * L * chiSize a * Cd
  set K2 := 32 * L * Cd ^ 2
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨min 1 (min (1 / (K1 + 1)) (r₀ / (K2 + 1))), by positivity, ?_⟩
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (r₀ / (K2 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ₁ ≤ r₀ / (K2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  intro P hP v hv hvρ
  have hm := hCd v ρ₁ hv.1 hvρ
  have hm0 : 0 ≤ dataSize a v := by
    unfold dataSize; exact mul_nonneg CW_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  refine exists_isSmallSol_wiener ha ha2 hP hv.1 hv.2 ?_ ?_
  · calc 64 * L * chiSize a * dataSize a v ≤ 64 * L * chiSize a * (Cd * ρ₁) := by gcongr
      _ = K1 * ρ₁ := by ring
      _ ≤ K1 * (1 / (K1 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · calc 32 * L * dataSize a v ^ 2 ≤ 32 * L * (Cd * ρ₁) ^ 2 := by gcongr
      _ = K2 * ρ₁ * ρ₁ := by ring
      _ ≤ K2 * ρ₁ * 1 := by gcongr
      _ ≤ K2 * (r₀ / (K2 + 1)) := by rw [mul_one]; gcongr
      _ ≤ r₀ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end MathlibExt.Analysis.Scattering.QuadGradForward3D
