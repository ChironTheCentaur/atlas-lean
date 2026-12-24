/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSDeriv

/-!
# Strong Continuity and the Derivative Law of the Tangential Group (rung M4b)

Rung M4b of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`sec:odd` step (ii): "the displacement derivative falls on the tests").

* `continuous_tanU_apply`: **strong continuity** of the tangential group: `y ↦ U(y) w` is
  continuous for every vector `w` of the OS Hilbert space (the `hcm`/`hcp` inputs of
  `eq_one_of_tests`).
* `hasDerivAt_tanU_hvec`: **the derivative law**. For tests `f_j` that are `C¹` along the
  tangential direction `m`, with `∂_m f_j = g_j` continuous, compactly supported and in the
  positive half,
  `d/dy U(y) [f] = - U(y) ∑_i [f with slot i replaced by g_i]`
  (the `hdm`/`hdp` inputs of `eq_one_of_tests`, for chart test vectors).

The proof telescopes `[f(· - t m)] - [f]` slot by slot (`hvec_mix_succ`), uses slot linearity
(`hvec_slot`) to pull out the factor `t`, and bounds the remainders with the limit Lipschitz
bound (`norm_hvec_le`, `norm_hvec_mix_sub_le`) and the uniform continuity of the tests.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology UniformSpace Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.MirrorSum
open scoped ComplexConjugate NNReal

variable {d : ℕ}

/-! ## Two rays give a limit on the line -/

/-- A limit along both rays `t ≥ 0` and `-t ≤ 0` is a limit on the line. -/
theorem tendsto_of_rays {X : Type*} [TopologicalSpace X] {g : ℝ → X} {c : X}
    (hp : Tendsto (fun t : ℝ≥0 => g (t : ℝ)) (𝓝 0) (𝓝 c))
    (hn : Tendsto (fun t : ℝ≥0 => g (-(t : ℝ))) (𝓝 0) (𝓝 c)) :
    Tendsto g (𝓝 0) (𝓝 c) := by
  rw [← nhdsLE_sup_nhdsGE, tendsto_sup]
  have h0 : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_real_toNNReal.tendsto (0 : ℝ)
  constructor
  · have hneg : Tendsto (fun y : ℝ => -y) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    have h1 : Tendsto (fun y : ℝ => (-y).toNNReal) (𝓝[≤] 0) (𝓝 0) :=
      (h0.comp hneg).mono_left nhdsWithin_le_nhds
    refine (hn.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 ≤ -y := neg_nonneg.2 hy
    simp only [Function.comp_apply, Real.coe_toNNReal _ hy', neg_neg]
  · refine (hp.comp (h0.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 ≤ y := hy
    simp only [Function.comp_apply, Real.coe_toNNReal _ hy']

variable {R : SiteReflection d} {ρ : RealReflection R}

/-! ## Uniform estimates for a finite family of tests -/

theorem GoodT.zero {B : ℕ} : GoodT ρ B (0 : (Fin d → ℝ) → ℝ) where
  cont := continuous_const
  supp _ hz := absurd rfl hz
  pos _ hz := absurd rfl hz

/-- A finite family of admissible tests is uniformly bounded. -/
theorem GoodT.exists_bound {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z, |f j z| ≤ C := by
  have hcs : ∀ j, HasCompactSupport (f j) := fun j =>
    HasCompactSupport.intro (isCompact_cube (B : ℝ)) fun z hz => by
      by_contra hne
      exact hz (mem_cube_of_abs_le ((hf j).supp z hne))
  choose Cb hCb using fun j => (hf j).cont.bounded_above_of_compact_support (hcs j)
  refine ⟨∑ j, |Cb j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j z => ?_⟩
  have h := hCb j z
  rw [Real.norm_eq_abs] at h
  exact h.trans ((le_abs_self _).trans
    (single_le_sum (f := fun j => |Cb j|) (fun j _ => abs_nonneg _) (mem_univ j)))

/-- **Uniform shift modulus**: a finite family of admissible tests is uniformly continuous along
any direction `m`. -/
theorem GoodT.shift_modulus {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j))
    (m : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ j z (s : ℝ), |s| < δ → |f j (z - s • m) - f j z| ≤ ε := by
  set HF : (Fin d → ℝ) → (Fin k → ℝ) := fun z j => f j z
  have hFcs : HasCompactSupport HF :=
    HasCompactSupport.intro (isCompact_cube (B : ℝ)) fun z hz => by
      funext j
      by_contra hne
      exact hz (mem_cube_of_abs_le ((hf j).supp z hne))
  have hUC : UniformContinuous HF :=
    hFcs.uniformContinuous_of_continuous (continuous_pi fun j => (hf j).cont)
  obtain ⟨δ, hδ, hδη⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
  refine ⟨δ / (‖m‖ + 1), by positivity, fun j z s hs => ?_⟩
  have hsm : ‖s • m‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |s| * ‖m‖ ≤ |s| * (‖m‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |s| * (‖m‖ + 1) < δ := by
      rwa [lt_div_iff₀ (by positivity)] at hs
    linarith
  have hdist : dist (z - s • m) z < δ := by
    rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have h := hδη hdist
  have := dist_le_pi_dist (HF (z - s • m)) (HF z) j
  rw [Real.dist_eq] at this
  exact this.trans h.le

/-- **Difference quotients converge uniformly**: if `s ↦ f_j(z + s m)` has derivative
`g_j(z + s m)` with `g_j` admissible, then `(f_j(z - t m) - f_j z)/t + g_j z → 0` uniformly. -/
theorem GoodT.diffQuot_modulus {k B : ℕ} {f g : Fin k → (Fin d → ℝ) → ℝ}
    (hg : ∀ j, GoodT ρ B (g j)) (m : Fin d → ℝ)
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • m)) (g j (z + s • m)) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ j z (t : ℝ), t ≠ 0 → |t| < δ →
      |t⁻¹ * (f j (z - t • m) - f j z) + g j z| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := GoodT.shift_modulus hg m hε
  refine ⟨δ, hδ, fun j z t ht htδ => ?_⟩
  set φ : ℝ → ℝ := fun s => f j (z - s • m) + s * g j z
  have hder : ∀ s, HasDerivAt φ (g j (z - s • m) * (-1) + 1 * g j z) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => f j (z + (-s) • m)) (g j (z + (-s) • m) * (-1)) s :=
      (hfg j z (-s)).comp s (hasDerivAt_neg s)
    simp only [neg_smul, ← sub_eq_add_neg] at h1
    exact h1.add ((hasDerivAt_id s).mul_const (g j z))
  have hb : ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖g j (z - s • m) * (-1) + 1 * g j z‖ ≤ ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, show g j (z - s • m) * (-1) + 1 * g j z = -(g j (z - s • m) - g j z)
      by ring, abs_neg]
    exact hmod j z s hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hder s).hasDerivWithinAt) hb (convex_ball 0 δ) (Metric.mem_ball_self hδ)
    (show t ∈ Metric.ball (0 : ℝ) δ by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  simp only [φ, Real.norm_eq_abs, sub_zero, zero_smul, zero_mul, add_zero] at hmvt
  have ht0 : 0 < |t| := abs_pos.2 ht
  have e : t⁻¹ * (f j (z - t • m) - f j z) + g j z =
      t⁻¹ * (f j (z - t • m) + t * g j z - f j z) := by
    field_simp
    ring
  rw [e, abs_mul, abs_inv]
  calc |t|⁻¹ * |f j (z - t • m) + t * g j z - f j z| ≤ |t|⁻¹ * (ε * |t|) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 ht0.le)
    _ = ε := by field_simp

/-! ## Slot linearity, in the form used below -/

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]

theorem hvec_update_add {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {k B : ℕ} {h : Fin k → (Fin d → ℝ) → ℝ} (hh : ∀ j, GoodT ρ B (h j))
    (i : Fin k) {u v : (Fin d → ℝ) → ℝ} (hu : GoodT ρ B u) (hv : GoodT ρ B v) :
    hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hh i (hu.add hv)))) =
      hvec (CMono.of _ (GoodT.tests (GoodT.update hh i hu))) +
        hvec (CMono.of _ (GoodT.tests (GoodT.update hh i hv))) := by
  have h0 := GoodT.tests (GoodT.update hh i (hu.add (hv.smul 1)))
  have e : Function.update h i (u + v) = Function.update h i (u + (1 : ℝ) • v) := by
    rw [one_smul]
  rw [hvec_of_congr e _ h0, hvec_slot hφ hM F h i u v 1 h0 (GoodT.tests (GoodT.update hh i hu))
    (GoodT.tests (GoodT.update hh i hv))]
  simp

theorem hvec_update_zero {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {k B : ℕ} {h : Fin k → (Fin d → ℝ) → ℝ} (hh : ∀ j, GoodT ρ B (h j))
    (i : Fin k) :
    hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hh i (GoodT.zero (B := B))))) =
      0 := by
  have h2 := hvec_update_add hφ hM F hh i (GoodT.zero (B := B)) (GoodT.zero (B := B))
  have e : Function.update h i ((0 : (Fin d → ℝ) → ℝ) + 0) = Function.update h i 0 := by
    rw [add_zero]
  rw [hvec_of_congr e _ (GoodT.tests (GoodT.update hh i (GoodT.zero (B := B))))] at h2
  exact left_eq_add.1 h2

theorem hvec_update_smul {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {k B : ℕ} {h : Fin k → (Fin d → ℝ) → ℝ} (hh : ∀ j, GoodT ρ B (h j))
    (i : Fin k) {u : (Fin d → ℝ) → ℝ} (hu : GoodT ρ B u) (c : ℝ) :
    hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hh i (hu.smul c)))) =
      (c : ℂ) • hvec (CMono.of _ (GoodT.tests (GoodT.update hh i hu))) := by
  have h0 := GoodT.tests (GoodT.update hh i ((GoodT.zero (B := B)).add (hu.smul c)))
  have e : Function.update h i (c • u) = Function.update h i (0 + c • u) := by rw [zero_add]
  rw [hvec_of_congr e _ h0, hvec_slot hφ hM F h i 0 u c h0
    (GoodT.tests (GoodT.update hh i (GoodT.zero (B := B)))) (GoodT.tests (GoodT.update hh i hu)),
    hvec_update_zero hφ hM F hh i, zero_add]

/-! ## Strong continuity of the tangential group -/

section Continuity

open KernelSpace

variable (F : ShiftFrame ρ) (M)

omit [Fact (IsPSDKernel (cKernel M ρ))] in
lemma ShiftFrame.ray_ok (σ : ℝ) :
    ∀ t : ℝ≥0, ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • (σ • F.m)) :=
  fun t z hz => by rw [smul_smul]; exact F.tan_ok _ z hz

omit [Fact (IsPSDKernel (cKernel M ρ))] in
lemma tanShift_ray (σ : ℝ) (t : ℝ≥0) :
    tanShift F M ((t : ℝ) * σ) = reindex (CMono.shift ((t : ℝ) • (σ • F.m)) (F.ray_ok σ t)) := by
  unfold tanShift
  congr 1
  funext b
  exact CMono.shift_congr (smul_smul _ _ _).symm _ _ b

/-- **The tangential shift is strongly continuous along a ray** on the kernel space. -/
theorem tanShift_tendsto_ray (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (σ : ℝ) (x : KernelSpace (cKernel M ρ)) :
    Tendsto (fun t : ℝ≥0 => tanShift F M ((t : ℝ) * σ) x) (𝓝 0) (𝓝 x) := by
  simp_rw [tanShift_ray]
  set u := σ • F.m
  have h0 : ∀ t : ℝ≥0, ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • (0 : Fin d → ℝ)) :=
    fun t z hz => by simpa using hz
  have hid : ∀ (t : ℝ≥0) (b : CMono ρ), CMono.shift ((t : ℝ) • (0 : Fin d → ℝ)) (h0 t) b = b :=
    fun t b => by
      rw [CMono.shift_congr (w := 0) (by simp) _ (fun z hz => by simpa using hz), CMono.shift_zero]
  have h11 : ∀ a b, Tendsto (fun t : ℝ≥0 =>
      cKernel M ρ (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) a)
      (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) b)) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b =>
    tendsto_cKernel_shift hd hφ hM F a b _ _ (F.ray_ok σ) (F.ray_ok σ)
  have h10 : ∀ a b, Tendsto (fun t : ℝ≥0 =>
      cKernel M ρ (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) a)
      b) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b => by
    have := tendsto_cKernel_shift hd hφ hM F a b _ _ (F.ray_ok σ) h0
    simpa only [hid] using this
  have h01 : ∀ a b, Tendsto (fun t : ℝ≥0 => cKernel M ρ a
      (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) b)) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b => by
    have := tendsto_cKernel_shift hd hφ hM F a b _ _ h0 (F.ray_ok σ)
    simpa only [hid] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ t : ℝ≥0, ‖reindex (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t)) x - x‖ ^ 2 =
      (form (fun a b => cKernel M ρ (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) a)
          (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) b)) x.coeff x.coeff -
        form (fun a b => cKernel M ρ (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) a) b)
          x.coeff x.coeff -
        (form (fun a b => cKernel M ρ a (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t) b))
          x.coeff x.coeff - form (cKernel M ρ) x.coeff x.coeff)).re := by
    intro t
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      inner_reindex_reindex, inner_reindex_left, inner_reindex_right, inner_def]
    rfl
  have hsq : Tendsto (fun t : ℝ≥0 => ‖reindex (CMono.shift ((t : ℝ) • u) (F.ray_ok σ t)) x - x‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    simp_rw [e]
    have hlim := ((tendsto_form h11 x.coeff x.coeff).sub (tendsto_form h10 x.coeff x.coeff)).sub
      ((tendsto_form h01 x.coeff x.coeff).sub
        (tendsto_const_nhds (x := form (cKernel M ρ) x.coeff x.coeff)))
    have := (Complex.continuous_re.tendsto _).comp hlim
    rw [show form (cKernel M ρ) x.coeff x.coeff - form (cKernel M ρ) x.coeff x.coeff -
      (form (cKernel M ρ) x.coeff x.coeff - form (cKernel M ρ) x.coeff x.coeff) = 0 by ring,
      Complex.zero_re] at this
    exact this
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this

/-- **The tangential shift is strongly continuous at `0`** on the kernel space. -/
theorem tanShift_tendsto (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (x : KernelSpace (cKernel M ρ)) :
    Tendsto (fun y : ℝ => tanShift F M y x) (𝓝 0) (𝓝 x) :=
  tendsto_of_rays (by simpa using tanShift_tendsto_ray (F := F) (M := M) hd hφ hM 1 x)
    (by simpa using tanShift_tendsto_ray (F := F) (M := M) hd hφ hM (-1) x)

/-- **The tangential group is strongly continuous at `0`** on the OS Hilbert space. -/
theorem tanU_tendsto (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (w : KernelHilbert (cKernel M ρ)) :
    Tendsto (fun y : ℝ => tanU F M hd hφ hM y w) (𝓝 0) (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt w (by positivity : 0 < ε / 3)
  have hP := Metric.tendsto_nhds.1 (tanShift_tendsto (F := F) (M := M) hd hφ hM x) (ε / 3)
    (by positivity)
  filter_upwards [hP] with t ht
  have h1 : dist (tanU F M hd hφ hM t w) (tanU F M hd hφ hM t x) ≤ dist w x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_tanU_apply_le F M hd hφ hM t _
  have h2 : dist (tanU F M hd hφ hM t (x : KernelHilbert (cKernel M ρ))) (x : KernelHilbert _) <
      ε / 3 := by
    rw [tanU, extend_coe, Completion.dist_eq]; exact ht
  calc dist (tanU F M hd hφ hM t w) w ≤ dist (tanU F M hd hφ hM t w) (tanU F M hd hφ hM t x) +
        dist (tanU F M hd hφ hM t (x : KernelHilbert _)) x + dist (x : KernelHilbert _) w :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (x : KernelHilbert _) w]; linarith
    _ = ε := by ring

/-- **Strong continuity of the tangential group**: `y ↦ U(y) w` is continuous for every `w`. -/
theorem continuous_tanU_apply (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (w : KernelHilbert (cKernel M ρ)) :
    Continuous fun y : ℝ => tanU F M hd hφ hM y w := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have h1 : Tendsto (fun y : ℝ => y - y₀) (𝓝 y₀) (𝓝 0) := by
    simpa using (continuous_sub_right y₀).tendsto y₀
  have h2 := ((tanU F M hd hφ hM y₀).continuous.tendsto w).comp
    ((tanU_tendsto (F := F) (M := M) hd hφ hM w).comp h1)
  refine h2.congr fun y => ?_
  have := congrArg (fun T => T w) (tanU_add F M hd hφ hM y₀ (y - y₀))
  simp only [add_sub_cancel] at this
  exact this.symm

end Continuity

/-! ## The derivative law -/

section Derivative

variable (F : ShiftFrame ρ) (M)

/-- The tangential translate of a tuple of tests. -/
def tshiftT {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) (t : ℝ) : Fin k → (Fin d → ℝ) → ℝ :=
  fun j z => f j (z - t • F.m)

/-- **The derivative law at `0`**: `d/dy U(y)[f] |_{y=0} = - ∑_i [f with slot i = ∂_m f_i]`. -/
theorem hasDerivAt_tanU_hvec_zero (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) {k B : ℕ} {f g : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ j, GoodT ρ B (f j)) (hg : ∀ j, GoodT ρ B (g j))
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • F.m)) (g j (z + s • F.m)) s) :
    HasDerivAt (fun y => tanU F M hd hφ hM y (hvec (CMono.of f (GoodT.tests hf))))
      (-∑ i, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))) 0 := by
  set B' := B + ⌈∑ j, |F.m j|⌉₊
  have hBB : B ≤ B' := Nat.le_add_right _ _
  have hf' : ∀ j, GoodT ρ B' (f j) := fun j => (hf j).mono hBB
  have hg' : ∀ j, GoodT ρ B' (g j) := fun j => (hg j).mono hBB
  have hft : ∀ t : ℝ, |t| ≤ 1 → ∀ j, GoodT ρ B' (tshiftT F f t j) := fun t ht j =>
    (hf j).tshift F ht
  obtain ⟨Cf, hCf0, hCf⟩ := GoodT.exists_bound hf
  obtain ⟨Cg, hCg0, hCg⟩ := GoodT.exists_bound hg
  set Mb : ℝ := 2 * Cf + 2 * Cg + 1
  have hMb0 : 0 ≤ Mb := by positivity
  set L := momentLipConst d (k + k) (fun _ => B' + 1) Mb
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * ((k : ℝ) * (k + 1) + 1))
  have hη : 0 < η := by positivity
  set ε' : ℝ := min 1 (η ^ 2 / (|L| + 1))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hsq : Real.sqrt (L * ε') ≤ η := by
    have h1 : L * ε' ≤ η ^ 2 := by
      calc L * ε' ≤ (|L| + 1) * ε' := mul_le_mul_of_nonneg_right (by linarith [le_abs_self L])
            hε'.le
        _ ≤ (|L| + 1) * (η ^ 2 / (|L| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = η ^ 2 := by field_simp
    calc Real.sqrt (L * ε') ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt h1
      _ = η := Real.sqrt_sq hη.le
  obtain ⟨δf, hδf, hmodf⟩ := GoodT.shift_modulus hf F.m hε'
  obtain ⟨δq, hδq, hmodq⟩ := GoodT.diffQuot_modulus hg F.m hfg hε'
  refine ⟨min 1 (min δf δq), lt_min one_pos (lt_min hδf hδq), fun t ht htδ => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  rw [dist_zero_right, Real.norm_eq_abs] at htδ
  have ht1 : |t| ≤ 1 := (htδ.trans_le (min_le_left _ _)).le
  have htf : |t| < δf := htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htq : |t| < δq := htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set ft := tshiftT F f t
  have hft' := hft t ht1
  -- the slope as a telescoping sum
  have hU : tanU F M hd hφ hM (0 + t) (hvec (CMono.of f (GoodT.tests hf))) =
      hvec (CMono.of ft (GoodT.tests hft')) := by
    rw [zero_add, tanU_hvec]; rfl
  have hU0 : tanU F M hd hφ hM 0 (hvec (CMono.of f (GoodT.tests hf))) =
      hvec (CMono.of f (GoodT.tests hf)) := by
    rw [tanU_zero]; rfl
  set u : ℕ → KernelHilbert (cKernel M ρ) := fun n =>
    hvec (CMono.of _ (GoodT.tests (GoodT.mix hf' hft' n)))
  have huk : u k = hvec (CMono.of ft (GoodT.tests hft')) :=
    hvec_of_congr (mix_k f ft) _ _
  have hu0 : u 0 = hvec (CMono.of f (GoodT.tests hf)) :=
    hvec_of_congr (mix_zero f ft) _ _
  have htel : hvec (CMono.of ft (GoodT.tests hft')) - hvec (CMono.of f (GoodT.tests hf)) =
      ∑ i : Fin k, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) := by
    rw [← huk, ← hu0, ← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hvec_mix_succ hφ hM F hf' hft' i
  rw [hU, hU0, htel, dist_eq_norm, sub_neg_eq_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  -- per-slot bound
  have hslot : ∀ i : Fin k,
      ‖t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) +
        hvec (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))‖ ≤ η + k * η := by
    intro i
    set q := t⁻¹ • (ft i - f i) + g i
    have hq : GoodT ρ B' q := (((hft' i).sub (hf' i)).smul _).add (hg' i)
    have e1 : t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.update (GoodT.mix hf' hft' i) i hq))) -
          hvec (CMono.of _ (GoodT.tests (GoodT.update (GoodT.mix hf' hft' i) i (hg' i)))) := by
      rw [hvec_update_add hφ hM F (GoodT.mix hf' hft' i) i (((hft' i).sub (hf' i)).smul _)
        (hg' i), hvec_update_smul hφ hM F (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i)),
        add_sub_cancel_right, Complex.coe_smul]
    have e2 : hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.mix (GoodT.update hf' i (hg' i))
          (GoodT.update hft' i (hg' i)) 0))) :=
      hvec_of_congr (mix_zero _ _).symm _ _
    have e3 : hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i (hg' i)))) =
        hvec (CMono.of _ (GoodT.tests (GoodT.mix (GoodT.update hf' i (hg' i))
          (GoodT.update hft' i (hg' i)) i))) :=
      hvec_of_congr (mix_update f ft i (g i)).symm _ _
    rw [e1, e2, e3, sub_add_eq_add_sub, add_sub_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- the difference-quotient remainder
      refine (norm_hvec_le hd hφ hM F (GoodT.update (GoodT.mix hf' hft' i) i hq) i hε' hMb0
        (fun j z => ?_) (fun z => ?_)).trans hsq
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]
          have := hmodq j z t ht htq
          have hg1 := hCg j z
          simp only [q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          calc |t⁻¹ * (ft j z - f j z) + g j z| ≤ ε' := this
            _ ≤ Mb := by simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]
          simp only [mix]
          split_ifs
          · have := hCf j (z - t • F.m)
            simp only [tshiftT, Mb]; linarith
          · have := hCf j z
            simp only [Mb]; linarith
      · simp only [Function.update_self, q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        exact hmodq i z t ht htq
    · -- switching the other slots
      rw [norm_sub_rev]
      have hmix := norm_hvec_mix_sub_le hd hφ hM F (GoodT.update hf' i (hg' i))
        (GoodT.update hft' i (hg' i)) hε' hMb0 (fun j z => ?_) (fun j z => ?_) (fun j z => ?_)
        (fun j z => ?_) i i.isLt.le
      · refine hmix.trans ?_
        have hik : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.isLt.le
        calc ((i : ℕ) : ℝ) * Real.sqrt (L * ε') ≤ k * η :=
              mul_le_mul hik hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
          _ = k * η := rfl
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]; have := hCg j z; simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]; have := hCf j z; simp only [Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self]; have := hCg j z; simp only [Mb]; linarith
        · rw [Function.update_of_ne hj]; have := hCf j (z - t • F.m)
          simp only [tshiftT, Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, sub_self, abs_zero]; exact hMb0
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          have := hmodf j z t htf
          simp only [tshiftT, Mb]; linarith
      · rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, sub_self, abs_zero]; exact hε'.le
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact hmodf j z t htf
  calc ‖∑ i : Fin k, (t⁻¹ • hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update
        (GoodT.mix hf' hft' i) i ((hft' i).sub (hf' i))))) +
        hvec (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))))‖
      ≤ ∑ i : Fin k, (η + k * η) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hslot i)
    _ = k * (k + 1) * η := by simp; ring
    _ < ε := by
        have hk : (0 : ℝ) ≤ k * (k + 1) := by positivity
        have : (k : ℝ) * (k + 1) * η = ε * ((k * (k + 1)) / (2 * (k * (k + 1) + 1))) := by
          simp only [η]; ring
        rw [this]
        have h2 : (k : ℝ) * (k + 1) / (2 * (k * (k + 1) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-- **The derivative law**: for tests that are `C¹` along `m`,
`d/dy U(y)[f] = - U(y) ∑_i [f with slot i = ∂_m f_i]` at every `y`. -/
theorem hasDerivAt_tanU_hvec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) {k B : ℕ} {f g : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ j, GoodT ρ B (f j)) (hg : ∀ j, GoodT ρ B (g j))
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • F.m)) (g j (z + s • F.m)) s)
    (y₀ : ℝ) :
    HasDerivAt (fun y => tanU F M hd hφ hM y (hvec (CMono.of f (GoodT.tests hf))))
      (tanU F M hd hφ hM y₀
        (-∑ i, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))))
      y₀ := by
  have h0 := hasDerivAt_tanU_hvec_zero (F := F) (M := M) hd hφ hM hf hg hfg
  have hG : HasDerivAt (fun y => tanU F M hd hφ hM y₀
      (tanU F M hd hφ hM y (hvec (CMono.of f (GoodT.tests hf)))))
      (tanU F M hd hφ hM y₀
        (-∑ i, hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i))))))
      (y₀ - y₀) := by
    rw [sub_self]
    exact ((tanU F M hd hφ hM y₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  refine (hG.comp_sub_const y₀ y₀).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have := congrArg (fun T => T (hvec (CMono.of f (GoodT.tests hf))))
    (tanU_add F M hd hφ hM y₀ (y - y₀))
  simp only [add_sub_cancel] at this
  exact this

end Derivative

/-! ## The critical Ising continuum limit -/

section Ising

/-- **Strong continuity of the Ising tangential group** in any frame. -/
theorem continuous_isingU_apply [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))]
    (w : KernelHilbert (cKernel (isingMoment hd.out) ρ)) :
    Continuous fun y : ℝ => isingU F y w :=
  continuous_tanU_apply (F := F) (M := _) hd.out _ _ w

/-- **The derivative law for the Ising tangential group** on chart test vectors with `C¹` tests. -/
theorem hasDerivAt_isingU_hvec [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))] {k B : ℕ}
    {f g : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, GoodT ρ B (f j)) (hg : ∀ j, GoodT ρ B (g j))
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • F.m)) (g j (z + s • F.m)) s)
    (y₀ : ℝ) :
    HasDerivAt (fun y => isingU F y (hvec (CMono.of f (GoodT.tests hf))))
      (isingU F y₀ (-∑ i, hvec (K := cKernel (isingMoment hd.out) ρ)
        (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))))) y₀ :=
  hasDerivAt_tanU_hvec (F := F) (M := _) hd.out _ _ hf hg hfg y₀

/-- Strong continuity in both summands of the `d = 3` direct sum. -/
theorem continuous_isingSumUi_apply (b : Bool) (w : isingSum b) :
    Continuous fun y : ℝ => isingSumUi y b w :=
  match b, w with
  | false, w => continuous_isingU_apply coordF3 w
  | true, w => continuous_isingU_apply diagF3 w

/-- **The vector inputs of `eq_one_of_tests` on the Ising direct sum, continuity discharged**:
only the per-frame strip vectors and derivative laws remain as hypotheses.

**Not usable for rotated tests**: `hW` at `j = 1, 2` asks for vectors bounded on the strip, but
the differentiated tests of a rotated tuple grow like `e^{j|Im z|}` (model case:
`WeightedStrip.not_stripVector_cos_smul`, #1243). Use `LawStripRep.exists_vectorInputs_heights`
(#1243). -/
theorem isingSum_inputs' {W : ∀ α : ℝ, ℕ → ℂ → isingSum (frameClass α)} {aV CV cV : ℝ}
    (hW : ∀ α, ∀ j ≤ 2, StripVector (isingSumSi (frameClass α)) aV CV cV (W α j))
    (hdW : ∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => isingSumUi y (frameClass α) (W α j z))
      (isingSumUi y (frameClass α) (W α (j + 1) z)) y) :
    (∀ α, ∀ j ≤ 2, StripVector isingSumS aV CV cV (fun z => inj (frameClass α) (W α j z))) ∧
    (∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => isingSumU y (inj (frameClass α) (W α j z)))
      (isingSumU y (inj (frameClass α) (W α (j + 1) z))) y) ∧
    (∀ α z, Continuous fun y => isingSumU y (inj (frameClass α) (W α 2 z))) :=
  isingSum_inputs hW hdW fun _ _ => continuous_isingSumUi_apply _ _

end Ising

end StatMech.Ising.Scaling.Transfer
