/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
import MathlibExtTest.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# Tests for `GeodesicKernelDiagonalSplit3D` (`BR-11a-2`, rung 2)

The split fires on the Euclidean family with weight `1 + t`. For straight lines and that weight the
remainder is exactly `|y - z|`, so the linear rate is sharp and the remainder is not differentiable
at the diagonal. Negative controls: a map `ψ` with the wrong leading term, or a density that is not
`1` on the diagonal, gives a remainder that does not vanish. Axiom guards.
-/

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The weight `W(z, ω, t) = 1 + t`. -/
noncomputable def testWeight : E3 × E3 × ℝ → ℝ := fun x => 1 + x.2.2

/-- The Jacobian expansion fires on the Euclidean family. -/
example : ∃ c, 0 ≤ c ∧ ∀ᶠ p in 𝓝 ((0 : E3), (0 : E3)),
    |expJac euclid (fun q t => (q.1 + t • q.2, q.2)) p - 1| ≤ c * ‖p.2‖ :=
  exists_expJac_sub_one_bound euclid_family (by simp)

/-- The split fires on the Euclidean family with weight `1 + t`. -/
example : ∃ V : Set (E3 × E3), IsOpen V ∧ ((0 : E3), (0 : E3)) ∈ V ∧
    ∃ ψ : E3 × E3 → E3, ∃ C₀ C₁ : ℝ, ∀ p ∈ V, p.1 ≠ p.2 →
      |cDiag euclid (fun q t => (q.1 + t • q.2, q.2)) testWeight ψ p| ≤ C₀ * ‖p.2 - p.1‖ ∧
      ‖fderiv ℝ (cDiag euclid (fun q t => (q.1 + t • q.2, q.2)) testWeight ψ) p‖ ≤ C₁ := by
  obtain ⟨V, hV, h0, ψ, -, C₀, C₁, -, -, -, -, -, -, h⟩ :=
    exists_curvedKernel_split euclid_family (z₀ := 0) (by simp) (W := testWeight)
      (fun ω _ => by unfold testWeight; fun_prop)
  exact ⟨V, hV, h0, ψ, C₀, C₁, fun p hp hne =>
    ⟨(h p hp hne).2.2.2.1, (h p hp hne).2.2.2.2.2⟩⟩

/-! ## The remainder for straight lines -/

/-- For straight lines and the weight `1 + t` the remainder is exactly `|y - z|`. -/
theorem flat_diagPart (p : E3 × E3) :
    diagPart testWeight (fun x => x.2 - x.1) (fun _ => 1) p = ‖p.2 - p.1‖ ∨ p.1 = p.2 := by
  by_cases h : p.1 = p.2
  · exact Or.inr h
  · left
    have hr : ‖p.2 - p.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
    simp only [diagPart, testWeight]
    field_simp
    ring

/-- A unit vector of `ℝ³`. -/
noncomputable def e0 : E3 := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

lemma e0_ne {t : ℝ} (ht : t ≠ 0) : ((0 : E3), t • e0).1 ≠ ((0 : E3), t • e0).2 := by
  have : e0 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_e0]; exact one_ne_zero)
  simpa using (smul_ne_zero ht this).symm

lemma tendsto_e0 : Tendsto (fun t : ℝ => ((0 : E3), t • e0)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
  ((by fun_prop : Continuous fun t : ℝ => ((0 : E3), t • e0)).tendsto' 0 _ (by simp)).mono_left
    nhdsWithin_le_nhds

/-- **No differentiable extension.** No function that agrees with the flat remainder off the
diagonal is differentiable at `(0, 0)`: the bounds of the split do not give the hypotheses of
`DiagonalVanishingKernelL2ToH1_3D` without a further approximation. -/
theorem not_differentiableAt_extension {c : E3 × E3 → ℝ}
    (hc : ∀ p : E3 × E3, p.1 ≠ p.2 →
      c p = diagPart testWeight (fun x => x.2 - x.1) (fun _ => 1) p) :
    ¬ DifferentiableAt ℝ c (0, 0) := by
  intro h
  have hline : DifferentiableAt ℝ (fun t : ℝ => c (0, t • e0)) 0 := by
    refine DifferentiableAt.comp (g := c) (0 : ℝ) ?_ (by fun_prop)
    simpa using h
  have hval : ∀ t : ℝ, t ≠ 0 → c (0, t • e0) = |t| := fun t ht => by
    rw [hc _ (e0_ne ht), (flat_diagPart _).resolve_right (e0_ne ht)]
    simp [norm_smul, norm_e0]
  have hev : (fun t : ℝ => c (0, t • e0)) =ᶠ[𝓝[≠] 0] fun t => |t| := by
    filter_upwards [self_mem_nhdsWithin] with t ht using hval t ht
  have h0 : c (0, (0 : ℝ) • e0) = |(0 : ℝ)| :=
    tendsto_nhds_unique
      ((hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have heq : (fun t : ℝ => c (0, t • e0)) = fun t => |t| := by
    funext t
    by_cases ht : t = 0
    · rw [ht]; exact h0
    · exact hval t ht
  rw [heq] at hline
  exact not_differentiableAt_abs_zero hline

/-- **The linear rate is sharp**: the flat remainder is not `O(|y - z|²)`. -/
example : ¬ ∃ C : ℝ, ∀ᶠ p in 𝓝 ((0 : E3), (0 : E3)), p.1 ≠ p.2 →
    |diagPart testWeight (fun x => x.2 - x.1) (fun _ => 1) p| ≤ C * ‖p.2 - p.1‖ ^ 2 := by
  rintro ⟨C, hC⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, (1 : ℝ) ≤ C * |t| := by
    filter_upwards [tendsto_e0.eventually hC, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have h := ht (e0_ne ht0')
    rw [(flat_diagPart _).resolve_right (e0_ne ht0')] at h
    simp only [sub_zero, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_abs] at h
    have hp : 0 < |t| := abs_pos.2 ht0'
    nlinarith
  have h2 : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ => C * |t|).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  exact absurd (ge_of_tendsto h2 h1) (by norm_num)

/-! ## Negative controls -/

/-- With the wrong leading term, `ψ = 2 (y - z)`, the remainder is `-3/4`, not `O(|y - z|)`. -/
example (p : E3 × E3) (h : p.1 ≠ p.2) :
    diagPart (fun _ => 1) (fun x => (2 : ℝ) • (x.2 - x.1)) (fun _ => 1) p = -(3 / 4) := by
  have hr : ‖p.2 - p.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
  simp only [diagPart, norm_smul, Real.norm_ofNat]
  field_simp
  norm_num

/-- With a density that is `2` on the diagonal the remainder is `-1/2`. -/
example (p : E3 × E3) (h : p.1 ≠ p.2) :
    diagPart (fun _ => 1) (fun x => x.2 - x.1) (fun _ => 2) p = -(1 / 2) := by
  have hr : ‖p.2 - p.1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
  simp only [diagPart]
  field_simp
  norm_num

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.exists_uniform_C2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_C2

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.diagPart_eq_blowUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagPart_eq_blowUp

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.diagPart_bounds_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagPart_bounds_at

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.exists_diagPart_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_diagPart_bounds

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.contDiff_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_det

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.hasFDerivAt_expMap_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_expMap_snd

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.contDiffAt_expJac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_expJac

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.exists_expJac_sub_one_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_expJac_sub_one_bound

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.curvedKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedKernel_eq

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D.exists_curvedKernel_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curvedKernel_split
