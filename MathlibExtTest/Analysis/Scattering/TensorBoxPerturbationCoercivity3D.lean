/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D` (BR-10i)

Axiom guards for every theorem. Controls:
* the hypothesis on `P` is met by the `H^{-1/2}_ν` multiplier `𝓕⁻¹ (ν + π²|ξ|²)^{-1/2} 𝓕`
  (`c = 1`), and by `t` times it (`c = t`);
* the headline fires end to end on `ℂ⁶ = Sym²(ℂ³)` with **non-zero** remainders: BR-10h's
  kernel control (diagonal `χ(x) χ(y) |x - y|`, #1550's flat amplitude, `C¹` off the diagonal
  only) and factorized control (`sin ⟨e₀, x⟩ · I₆` with #1562's `κ(θ) = 2 + cos θ` witness),
  in two ways:
  * `P = t · 𝓕⁻¹ (ν + π²|ξ|²)^{-1/2} 𝓕` and `t = 2 (epsFac + epsKer)` (threshold with
    equality);
  * **`P` fixed** (`𝓕⁻¹ (ν + π²|ξ|²)^{-1/2} 𝓕`, `c = 1`) and both remainders scaled by
    `δ = 1 / (2 (E + 1))`, `E` the unscaled `epsFac + epsKer`, so the remainders are made small
    against a fixed `c`, as in use.
-/

open MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D
open MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D (kerSym factSymMat)
open MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D (C6)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real SchwartzMap LineDeriv Metric
open scoped ComplexInnerProductSpace FourierTransform

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.hmQ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hmQ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.HalfCoercive.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HalfCoercive.mono

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.HalfCoercive.smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HalfCoercive.smul

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.HalfCoercive.add_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HalfCoercive.add_family

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.HalfCoercive.add_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HalfCoercive.add_two

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.HalfCoercive.add_two_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HalfCoercive.add_two_half

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.halfFormBound_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfFormBound_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.measurable_invHalfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_invHalfWeight

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.abs_invHalfWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_invHalfWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.inner_fmul_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fmul_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.re_inner_invHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_invHalf

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.halfCoercive_invHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfCoercive_invHalf

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.halfCoercive_fmul_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfCoercive_fmul_inv

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.halfFormBound_kerSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfFormBound_kerSym

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.halfFormBound_factSymMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfFormBound_factSymMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.tensor_box_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensor_box_lower

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.tensor_box_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensor_box_coercive

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.tensor_box_coercive_sym2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensor_box_coercive_sym2

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.sqrt_sq_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_sq_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.epsKer_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms epsKer_smul

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.weakConst_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakConst_smul

/--
info: 'MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D.epsFac_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms epsFac_smul

/-! ## Controls copied from BR-10h's twin -/

/-- The flat remainder amplitude `|x - y|`. -/
noncomputable def flatAmp (p : E3 × E3) : ℝ := ‖p.1 - p.2‖

/-- Off the diagonal `|x - y|` is `C¹` with full derivative at most `2`. -/
lemma flatAmp_spec {p : E3 × E3} (hp : p.1 ≠ p.2) :
    |flatAmp p| ≤ 1 * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 flatAmp p ∧ ‖fderiv ℝ flatAmp p‖ ≤ 2 := by
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
  have hc : ContDiffAt ℝ 1 flatAmp p := ContDiffAt.norm ℝ (by fun_prop) hne
  refine ⟨by simp [flatAmp], hc, ?_⟩
  have hL : LipschitzWith 2 flatAmp := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, flatAmp, flatAmp]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : x.1 - x.2 - (y.1 - y.2) = (x - y).1 - (x - y).2 := by simp; abel
    rw [e]
    have h1 := norm_sub_le (x - y).1 (x - y).2
    have h2 := norm_fst_le (x - y)
    have h3 := norm_snd_le (x - y)
    push_cast; linarith
  simpa using (hc.differentiableAt (by norm_num)).hasFDerivAt.le_of_lipschitz hL

/-- A smooth cut-off, `1` on the unit ball, supported in the ball of radius `3`. -/
lemma exists_cutoff : ∃ χ : E3 → ℝ, ∃ M : ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧ 0 ≤ M ∧
    ContDiff ℝ 1 χ ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ M / 3) ∧
    tsupport χ ⊆ ball (0 : E3) 3 := by
  obtain ⟨β, hβ⟩ : ∃ β : ContDiffBump (0 : E3), β.rIn = 1 ∧ β.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  obtain ⟨M, hM⟩ := (β.contDiff (n := 1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨β, 3 * M, fun x hx => β.one_of_mem_closedBall (by rwa [hβ.1]), by positivity,
    β.contDiff, fun x => ?_, fun x => (hM x).trans_eq (by ring), ?_⟩
  · rw [abs_of_nonneg β.nonneg]; exact β.le_one
  · rw [β.tsupport_eq, hβ.2]; exact closedBall_subset_ball (by norm_num)

theorem zeroAmp {C₀ C₁ D : ℝ} (hD : 0 < D) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    OffDiagAmplitude (fun _ _ => 0) (fun _ _ => 0) C₀ C₁ D where
  D_pos := hD
  C₀_nonneg := hC₀
  C₁_nonneg := hC₁
  meas := measurable_const
  meas' _ := measurable_const
  deriv _ _ _ := hasFDerivAt_const _ _
  le x y := by simp only [abs_zero]; positivity
  le' _ _ _ := by simpa using hC₁
  supp _ _ _ := ⟨rfl, rfl⟩

theorem anisoAdm_witness :
    AnisoAdm 1 1 3 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 3) (by norm_num)) :=
  anisoAdm_gaussCutoff one_pos (by fun_prop) one_pos
    (fun θ => by linarith [Real.neg_one_le_cos θ]) (fun θ => by linarith [Real.cos_le_one θ])
    (by norm_num)

theorem fderiv_sin_inner (w x v : E3) :
    fderiv ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x v =
      Real.cos (inner ℝ w x) * inner ℝ w v := by
  have h := ((innerSL ℝ w).hasFDerivAt (x := x)).sin
  simp only [innerSL_apply_apply] at h
  rw [h.fderiv]
  simp

theorem abs_fderiv_sin_inner_le (w x v : E3) :
    |fderiv ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x v| ≤ ‖w‖ * ‖v‖ := by
  rw [fderiv_sin_inner, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (abs_real_inner_le_norm w v)

/-- The coefficient `C(x) = sin ⟨w, x⟩ · I₆`. -/
noncomputable def cDiag (w : E3) (_k : Unit) (i j : Fin 6) (x : E3) : ℝ :=
  if i = j then Real.sin (inner ℝ w x) else 0

theorem cDiag_temperate (w : E3) (k : Unit) (i j : Fin 6) : (cDiag w k i j).HasTemperateGrowth := by
  unfold cDiag
  split_ifs
  · fun_prop
  · fun_prop

theorem cDiag_le (w : E3) (k : Unit) (i j : Fin 6) (x : E3) : |cDiag w k i j x| ≤ 1 := by
  unfold cDiag
  split_ifs
  · exact Real.abs_sin_le_one _
  · simp

theorem cDiag_deriv_le (w : E3) (k : Unit) (i j : Fin 6) (x v : E3) :
    |fderiv ℝ (cDiag w k i j) x v| ≤ ‖w‖ * ‖v‖ := by
  unfold cDiag
  split_ifs
  · exact abs_fderiv_sin_inner_le w x v
  · simp; positivity

/-! ## The hypothesis on `P` is not vacuous -/

example {ν : ℝ} (hν : 0 < ν) : HalfCoercive ν 1 (invHalf (F := C6) hν) :=
  halfCoercive_invHalf hν

example {ν : ℝ} (hν : 0 < ν) (f : 𝓢(E3, C6)) :
    (⟪invHalf hν (f.toLp 2), f.toLp 2⟫).re = ∫ ξ, ‖𝓕 (f : E3 → C6) ξ‖ ^ 2 / halfWeight ν ξ :=
  (re_inner_invHalf hν f).trans rfl

/-! ## The headline fires on `Sym²(ℂ³)` with non-zero remainders -/

/-- **End to end on `ℂ⁶`**: `P = t · 𝓕⁻¹ (ν + π²|ξ|²)^{-1/2} 𝓕`, `R_fac` from the factor
`sin ⟨e₀, x⟩ · I₆` (non-zero), `R_diag` from the kernel `χ(x) χ(y) |x - y| · I₆`; with
`t = 2 (epsFac + epsKer)` the perturbed operator is `H^{-1/2}_ν`-coercive with constant `t / 2`. -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ χ : E3 → ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧
    ∃ (c : Fin 6 → Fin 6 → E3 → E3 → ℝ) (c' cT' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ))
      (C₀ C₁ D : ℝ) (hK : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
      (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D) (t : ℝ),
      (∀ i x y, c i i x y = χ x * χ y * flatAmp (x, y) ∨ x = y) ∧ 0 ≤ t ∧
      HalfCoercive ν (t / 2) ((t : ℂ) • invHalf hν +
        factSymMat {()} anisoAdm_witness (φ := fun _ _ _ => 1) (by fun_prop)
          (fun _ _ _ => by simp) (cDiag_temperate (ej 0)) (B := fun _ => 1) (cDiag_le (ej 0)) A +
        kerSym hK hT) := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := offDiagAmplitude_cutAmp (χ := χ) (a := flatAmp) (z₀ := 0)
    (C₀ := 1) (C₁ := 2) (L := 3) (M := M) (by norm_num) zero_le_one zero_le_two hM hχ hχ1 hχ' hs
    fun p _ _ hp => flatAmp_spec hp
  have hD : (0 : ℝ) < 3 * 3 := by norm_num
  have hC₁ : (0 : ℝ) ≤ 2 + 4 * M * 1 := by positivity
  set c : Fin 6 → Fin 6 → E3 → E3 → ℝ :=
    fun i j x y => if i = j then cutAmp χ flatAmp (x, y) else 0
  have hK : ∀ i j, OffDiagAmplitude (c i j) (fun x y => if i = j then c₁ x y else 0) 1
      (2 + 4 * M * 1) (3 * 3) := fun i j => by
    by_cases hij : i = j
    · simp only [c, hij, ite_true]; exact h₁
    · simp only [c, hij, ite_false]; exact zeroAmp hD zero_le_one hC₁
  have hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x)
      (fun x y => if j = i then c₂ x y else 0) 1 (2 + 4 * M * 1) (3 * 3) := fun i j => by
    by_cases hji : j = i
    · simp only [c, hji, ite_true]; exact h₂
    · simp only [c, hji, ite_false]; exact zeroAmp hD zero_le_one hC₁
  set e := epsFac 6 ν 1 1 3 a₀ ‖ej 0‖ (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 3) (by norm_num))
      {()} (fun _ _ _ => 1) (fun _ => 1) + epsKer 6 ν 1 (2 + 4 * M * 1) (3 * 3) with he
  have he0 : 0 ≤ e := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ht : 0 ≤ 2 * e := by positivity
  refine ⟨χ, h1, c, _, _, 1, 2 + 4 * M * 1, 3 * 3, hK, hT, 2 * e, fun i x y => ?_, ht, ?_⟩
  · by_cases hxy : x = y
    · exact Or.inr hxy
    · left; simp [c, cutAmp, Set.indicator, hxy]
  · exact tensor_box_coercive_sym2 hK hT {()} anisoAdm_witness (φ := fun _ _ _ => 1)
      (by fun_prop) (fun _ _ _ => by simp) (cDiag_temperate (ej 0)) (B := fun _ => 1) (cDiag_le (ej 0)) A
      (B' := fun _ => ‖ej 0‖) (cDiag_deriv_le (ej 0)) (norm_nonneg (ej 0))
      (fun i j v x p => by simpa [gradAmp] using cDiag_deriv_le (ej 0) () i j x v) ha₀ hA hν _
      (halfCoercive_fmul_inv hν ht) (by rw [← he]; linarith)

/-! ## The threshold met with `P` fixed: small remainders -/

/-- The scaled flat amplitude `δ |x - y|`. -/
lemma flatAmp_spec_smul {δ : ℝ} (hδ : 0 ≤ δ) {p : E3 × E3} (hp : p.1 ≠ p.2) :
    |δ * flatAmp p| ≤ δ * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 (fun q => δ * flatAmp q) p ∧
      ‖fderiv ℝ (fun q => δ * flatAmp q) p‖ ≤ δ * 2 := by
  obtain ⟨h1, h2, h3⟩ := flatAmp_spec hp
  refine ⟨?_, contDiffAt_const.mul h2, ?_⟩
  · rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (by simpa using h1) hδ
  · rw [fderiv_const_mul (h2.differentiableAt (by norm_num)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left h3 hδ

/-- The scaled coefficient `δ sin ⟨w, x⟩ · I₆`. -/
noncomputable def cDiagS (δ : ℝ) (w : E3) (_k : Unit) (i j : Fin 6) (x : E3) : ℝ :=
  if i = j then δ * Real.sin (inner ℝ w x) else 0

theorem cDiagS_temperate (δ : ℝ) (w : E3) (k : Unit) (i j : Fin 6) :
    (cDiagS δ w k i j).HasTemperateGrowth := by
  unfold cDiagS
  split_ifs
  · fun_prop
  · fun_prop

theorem cDiagS_le {δ : ℝ} (hδ : 0 ≤ δ) (w : E3) (k : Unit) (i j : Fin 6) (x : E3) :
    |cDiagS δ w k i j x| ≤ δ := by
  unfold cDiagS
  split_ifs
  · rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ (Real.abs_sin_le_one _)
  · simpa using hδ

theorem cDiagS_deriv_le {δ : ℝ} (hδ : 0 ≤ δ) (w : E3) (k : Unit) (i j : Fin 6) (x v : E3) :
    |fderiv ℝ (cDiagS δ w k i j) x v| ≤ δ * ‖w‖ * ‖v‖ := by
  unfold cDiagS
  split_ifs
  · have hd : DifferentiableAt ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x := by
      simpa using ((innerSL ℝ w).differentiableAt (x := x)).sin
    rw [fderiv_const_mul hd]
    change |δ * fderiv ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x v| ≤ _
    rw [abs_mul, abs_of_nonneg hδ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_fderiv_sin_inner_le w x v) hδ
  · simp; positivity

/-- **`P` fixed, remainders small.** With `P = 𝓕⁻¹ (ν + π²|ξ|²)^{-1/2} 𝓕` (`c = 1`), the
kernel `δ χ(x) χ(y) |x - y| · I₆` and the factor `δ sin ⟨e₀, x⟩ · I₆` with `δ > 0` small, the
perturbed operator is `H^{-1/2}_ν`-coercive with constant `1 / 2`. -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ χ : E3 → ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧
    ∃ (c : Fin 6 → Fin 6 → E3 → E3 → ℝ) (c' cT' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ))
      (C₀ C₁ D : ℝ) (hK : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
      (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D),
      (∀ i x y, c i i x y = χ x * χ y * (δ * flatAmp (x, y)) ∨ x = y) ∧
      HalfCoercive ν (1 / 2) (invHalf hν +
        factSymMat {()} anisoAdm_witness (φ := fun _ _ _ => 1) (by fun_prop)
          (fun _ _ _ => by simp) (cDiagS_temperate δ (ej 0)) (B := fun _ => δ)
          (cDiagS_le hδ.le (ej 0)) A +
        kerSym hK hT) := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  set E := epsFac 6 ν 1 1 3 a₀ ‖ej 0‖ (fun θ => 2 + Real.cos θ)
      (gaussCutoff (S := 3) (by norm_num)) {()} (fun _ _ _ => 1) (fun _ => 1) +
    epsKer 6 ν 1 (2 + 4 * M * 1) (3 * 3) with hE
  have hE0 : 0 ≤ E := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set δ : ℝ := 1 / (2 * (E + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := offDiagAmplitude_cutAmp (χ := χ)
    (a := fun q => δ * flatAmp q) (z₀ := 0) (C₀ := δ) (C₁ := δ * 2) (L := 3) (M := M)
    (by norm_num) hδ.le (by positivity) hM hχ hχ1 hχ' hs fun p _ _ hp => flatAmp_spec_smul hδ.le hp
  have hD : (0 : ℝ) < 3 * 3 := by norm_num
  have hC₁ : (0 : ℝ) ≤ δ * 2 + 4 * M * δ := by positivity
  set c : Fin 6 → Fin 6 → E3 → E3 → ℝ :=
    fun i j x y => if i = j then cutAmp χ (fun q => δ * flatAmp q) (x, y) else 0
  have hK : ∀ i j, OffDiagAmplitude (c i j) (fun x y => if i = j then c₁ x y else 0) δ
      (δ * 2 + 4 * M * δ) (3 * 3) := fun i j => by
    by_cases hij : i = j
    · simp only [c, hij, ite_true]; exact h₁
    · simp only [c, hij, ite_false]; exact zeroAmp hD hδ.le hC₁
  have hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x)
      (fun x y => if j = i then c₂ x y else 0) δ (δ * 2 + 4 * M * δ) (3 * 3) := fun i j => by
    by_cases hji : j = i
    · simp only [c, hji, ite_true]; exact h₂
    · simp only [c, hji, ite_false]; exact zeroAmp hD hδ.le hC₁
  have eK : epsKer 6 ν δ (δ * 2 + 4 * M * δ) (3 * 3) =
      δ * epsKer 6 ν 1 (2 + 4 * M * 1) (3 * 3) := by
    rw [← epsKer_smul hδ.le]
    congr 1 <;> ring
  have eF : epsFac 6 ν 1 1 3 a₀ (δ * ‖ej 0‖) (fun θ => 2 + Real.cos θ)
      (gaussCutoff (S := 3) (by norm_num)) {()} (fun _ _ _ => 1) (fun _ => δ) =
      δ * epsFac 6 ν 1 1 3 a₀ ‖ej 0‖ (fun θ => 2 + Real.cos θ)
        (gaussCutoff (S := 3) (by norm_num)) {()} (fun _ _ _ => 1) (fun _ => 1) := by
    rw [← epsFac_smul hδ.le]
    simp only [mul_one]
  have hsmall : epsFac 6 ν 1 1 3 a₀ (δ * ‖ej 0‖) (fun θ => 2 + Real.cos θ)
      (gaussCutoff (S := 3) (by norm_num)) {()} (fun _ _ _ => 1) (fun _ => δ) +
      epsKer 6 ν δ (δ * 2 + 4 * M * δ) (3 * 3) ≤ 1 / 2 := by
    rw [eK, eF, ← mul_add, ← hE, hδdef, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨δ, hδ, χ, h1, c, _, _, δ, δ * 2 + 4 * M * δ, 3 * 3, hK, hT, fun i x y => ?_, ?_⟩
  · by_cases hxy : x = y
    · exact Or.inr hxy
    · left; simp [c, cutAmp, Set.indicator, hxy]
  · exact tensor_box_coercive_sym2 hK hT {()} anisoAdm_witness (φ := fun _ _ _ => 1)
      (by fun_prop) (fun _ _ _ => by simp) (cDiagS_temperate δ (ej 0)) (B := fun _ => δ)
      (cDiagS_le hδ.le (ej 0)) A (B' := fun _ => δ * ‖ej 0‖) (cDiagS_deriv_le hδ.le (ej 0))
      (by positivity)
      (fun i j v x p => by simpa [gradAmp] using cDiagS_deriv_le hδ.le (ej 0) () i j x v)
      ha₀ hA hν _ (halfCoercive_invHalf hν) hsmall
