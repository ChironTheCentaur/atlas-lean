/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D` (BR-10h)

Axiom guards for every theorem. Controls:
* the lift is faithful: the matrix of identities is the identity of `L²(ℝ³; ℂⁿ)`, and its
  Frobenius constant is `√n`, not `1` or `n`;
* the kernel headline fires on `ℂ⁶` for the diagonal matrix with entries `χ(x) χ(y) |x - y|`
  (#1550's flat amplitude, `C¹` off the diagonal only);
* a non-diagonal kernel control: the single entry `C₀₁ = χ(x) χ(y) |x - y|`, `C₁₀ = 0`, so the
  transpose swaps `(i, j) ↔ (j, i)`;
* the factorized headline fires on `ℂ⁶` for the diagonal matrix coefficient `sin ⟨w, x⟩ · I`
  with #1562's non-constant `κ(θ) = 2 + cos θ` witness.
-/

open MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real SchwartzMap LineDeriv Metric
open scoped ComplexInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.comp_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_ae

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.embed_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms embed_ae

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.comp_embed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_embed

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_sq_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.sc_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sc_apply

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.comp_toLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_toLp

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.sc_lineDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sc_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.frob_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.sum_sq_mulVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_mulVec_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.comp_matOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_matOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.sqrt_sum_norm_comp_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_sum_norm_comp_sq

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_matOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_matOp_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_matOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_matOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_symEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_symEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_symEntry_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_symEntry_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_matOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_matOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.frob_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_const

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_symEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_symEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_matOp_symEntry_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_matOp_symEntry_self

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_kerEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kerEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_kerMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kerMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_kerSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kerSym

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_kerSym_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kerSym_self

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_kerSym_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kerSym_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_op_ej' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_op_ej

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_kerSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_kerSym

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_kerMat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kerMat_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_kerMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_kerMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.kerWeak_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerWeak_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.kerSym_halfSobolev_hyps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerSym_halfSobolev_hyps

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_factEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_factMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_factSymMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factSymMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.inner_factSymMat_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factSymMat_self

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_factEntry_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factEntry_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_factAdjEntry_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factAdjEntry_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.B_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms B_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_factSymMat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factSymMat_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_factMat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factMat_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.norm_factAdjMat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factAdjMat_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_factEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_factAdjEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factAdjEntry

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_factSymMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factSymMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_factMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.weak_factAdjMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factAdjMat

/--
info: 'MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D.factSymMat_halfSobolev_hyps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factSymMat_halfSobolev_hyps

/-! ## The lift is faithful -/

theorem comp_inj {n : ℕ} {u w : Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2}
    (h : ∀ i, comp i u = comp i w) : u = w := by
  have h0 : ‖u - w‖ ^ 2 = 0 := by
    rw [norm_sq_eq_sum]
    simp [map_sub, h]
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0

/-- The matrix of identities is the identity. -/
theorem matOp_id {n : ℕ} (u : Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2) :
    matOp (fun i j => if i = j then LinearMap.id else 0) u = u := by
  refine comp_inj fun k => ?_
  rw [comp_matOp, Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

example : frob (fun i j : Fin 6 => if i = j then (1 : ℝ) else 0) = √6 := by
  rw [frob]
  simp

/-! ## The kernel headline fires on `ℂ⁶` -/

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

/-- **The kernel headline fires** for the diagonal matrix `χ(x) χ(y) |x - y| · I₆`. -/
example : ∃ χ : E3 → ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧
    ∃ (c : Fin 6 → Fin 6 → E3 → E3 → ℝ) (c' cT' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ))
      (C₀ C₁ D : ℝ) (h : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
      (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D),
      (∀ i x y, c i i x y = χ x * χ y * flatAmp (x, y) ∨ x = y) ∧
      (∀ u w, ⟪kerSym h hT u, w⟫ = ⟪u, kerSym h hT w⟫) ∧
      (∀ u, ‖kerSym h hT u‖ ≤ 6 * (4 * π * D ^ 2 * C₀) * ‖u‖) ∧
      ∀ (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin 6))),
        ‖⟪(∂_{ej k} ψ).toLp 2, kerSym h hT (u.toLp 2)⟫‖ ≤
          6 * (4 * π * D * (C₁ + 2 * C₀)) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := offDiagAmplitude_cutAmp (χ := χ) (a := flatAmp) (z₀ := 0)
    (C₀ := 1) (C₁ := 2) (L := 3) (M := M) (by norm_num) zero_le_one zero_le_two hM hχ hχ1 hχ' hs
    fun p _ _ hp => flatAmp_spec hp
  have hD : (0 : ℝ) < 3 * 3 := by norm_num
  have hC₁ : (0 : ℝ) ≤ 2 + 4 * M * 1 := by positivity
  set c : Fin 6 → Fin 6 → E3 → E3 → ℝ :=
    fun i j x y => if i = j then cutAmp χ flatAmp (x, y) else 0
  have h : ∀ i j, OffDiagAmplitude (c i j) (fun x y => if i = j then c₁ x y else 0) 1
      (2 + 4 * M * 1) (3 * 3) := fun i j => by
    by_cases hij : i = j
    · simp only [c, hij, ite_true]; exact h₁
    · simp only [c, hij, ite_false]; exact zeroAmp hD zero_le_one hC₁
  have hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x)
      (fun x y => if j = i then c₂ x y else 0) 1 (2 + 4 * M * 1) (3 * 3) := fun i j => by
    by_cases hji : j = i
    · simp only [c, hji, ite_true]; exact h₂
    · simp only [c, hji, ite_false]; exact zeroAmp hD zero_le_one hC₁
  obtain ⟨hs1, hs2, hs3⟩ := kerSym_halfSobolev_hyps h hT (by norm_num : 0 < 6)
  refine ⟨χ, h1, c, _, _, 1, 2 + 4 * M * 1, 3 * 3, h, hT, fun i x y => ?_, hs1, ?_, ?_⟩
  · by_cases hxy : x = y
    · exact Or.inr hxy
    · left; simp [c, cutAmp, Set.indicator, hxy]
  · exact_mod_cast hs2
  · exact_mod_cast hs3

/-- **A non-diagonal control**: the kernel has the single entry `C₀₁(x, y) = χ(x) χ(y) |x - y|`
and `C₁₀ = 0`, so the transpose `C(y, x)ᵀ` really swaps `(i, j) ↔ (j, i)`: its only non-zero entry is
`(1, 0)`, with amplitude `C₀₁(y, x)`. The headline still fires. -/
example : ∃ χ : E3 → ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧
    ∃ (c : Fin 6 → Fin 6 → E3 → E3 → ℝ) (c' cT' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ))
      (C₀ C₁ D : ℝ) (h : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
      (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D),
      (∀ x y, c 0 1 x y = χ x * χ y * flatAmp (x, y) ∨ x = y) ∧ (∀ x y, c 1 0 x y = 0) ∧
      (∀ u w, ⟪kerSym h hT u, w⟫ = ⟪u, kerSym h hT w⟫) ∧
      (∀ u, ‖kerSym h hT u‖ ≤ 6 * (4 * π * D ^ 2 * C₀) * ‖u‖) ∧
      ∀ (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin 6))),
        ‖⟪(∂_{ej k} ψ).toLp 2, kerSym h hT (u.toLp 2)⟫‖ ≤
          6 * (4 * π * D * (C₁ + 2 * C₀)) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := offDiagAmplitude_cutAmp (χ := χ) (a := flatAmp) (z₀ := 0)
    (C₀ := 1) (C₁ := 2) (L := 3) (M := M) (by norm_num) zero_le_one zero_le_two hM hχ hχ1 hχ' hs
    fun p _ _ hp => flatAmp_spec hp
  have hD : (0 : ℝ) < 3 * 3 := by norm_num
  have hC₁ : (0 : ℝ) ≤ 2 + 4 * M * 1 := by positivity
  set c : Fin 6 → Fin 6 → E3 → E3 → ℝ :=
    fun i j x y => if i = 0 ∧ j = 1 then cutAmp χ flatAmp (x, y) else 0
  have h : ∀ i j, OffDiagAmplitude (c i j) (fun x y => if i = 0 ∧ j = 1 then c₁ x y else 0) 1
      (2 + 4 * M * 1) (3 * 3) := fun i j => by
    by_cases hij : i = 0 ∧ j = 1
    · simp only [c, hij, and_self, ite_true]; exact h₁
    · simp only [c, hij, ite_false]; exact zeroAmp hD zero_le_one hC₁
  have hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x)
      (fun x y => if j = 0 ∧ i = 1 then c₂ x y else 0) 1 (2 + 4 * M * 1) (3 * 3) :=
    fun i j => by
    by_cases hji : j = 0 ∧ i = 1
    · simp only [c, hji, and_self, ite_true]; exact h₂
    · simp only [c, hji, ite_false]; exact zeroAmp hD zero_le_one hC₁
  obtain ⟨hs1, hs2, hs3⟩ := kerSym_halfSobolev_hyps h hT (by norm_num : 0 < 6)
  refine ⟨χ, h1, c, _, _, 1, 2 + 4 * M * 1, 3 * 3, h, hT, fun x y => ?_, fun x y => ?_, hs1,
    ?_, ?_⟩
  · by_cases hxy : x = y
    · exact Or.inr hxy
    · left; simp [c, cutAmp, Set.indicator, hxy]
  · simp [c]
  · exact_mod_cast hs2
  · exact_mod_cast hs3

/-! ## The factorized headline fires on `ℂ⁶` -/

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

/-- **The factorized headline fires** for `T h = sin ⟨w, x⟩ K h` on `ℂ⁶`, with `φ ≡ 1`. -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (w : E3) :=
  factSymMat_halfSobolev_hyps {()} anisoAdm_witness (φ := fun _ _ _ => 1) (by fun_prop)
    (fun _ _ _ => by simp) (cDiag_temperate w) (B := fun _ => 1) (cDiag_le w) A
    (B' := fun _ => ‖w‖) (cDiag_deriv_le w) (norm_nonneg w)
    (fun i j v x p => by simpa [gradAmp] using cDiag_deriv_le w () i j x v) ha₀ hA
    (n := 6) (by norm_num)
