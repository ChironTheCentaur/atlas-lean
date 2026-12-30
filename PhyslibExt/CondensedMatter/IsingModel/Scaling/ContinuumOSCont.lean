/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSBound

/-!
# Strong Continuity of the OS Time Shift and the Transfer Operator

Rung M2c of the operator model for `ShiftOrbitTests.eq_one_of_tests`, and the assembly of rung M2:
the time shift of the OS space of the continuum Ising field is strongly continuous at `0`, so
`osSemigroup` needs no further input and the transfer operator `S = e^{-H}` exists outright.

* `IsMomentLimit.sub_le`: the uniform sup-norm Lipschitz bound of the lattice moments
  (`latticeMoment_sub_le`) passes to the limit.
* `CMono.box_shift_le`: translating by `v` grows the canonical box by at most `⌈∑ |v_j|⌉`.
* `abs_cKernel_shift_sub_le`, `tendsto_cKernel_shift`: the reflection kernel of two translated
  monomials is continuous in the translations at `0` (uniform continuity of compactly supported
  tests).
* `timeShift_tendsto`: `T_t x → x` as `t → 0`.
* `osSemigroup'`, `transferS_spec`: the semigroup and transfer operator of any moment limit.
* `isingS F`, `isingU F y`: for the critical Ising continuum limit and a frame, the transfer
  operator with `0 ≤ S`, `‖S‖ ≤ 1`, and the tangential contractions `U(y)` commuting with it
  (`isingS_isingU_spec`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ComplexConjugate NNReal

variable {d : ℕ}

/-- **The sup-norm Lipschitz bound of the moments passes to the limit.** -/
theorem IsMomentLimit.sub_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f g : Fin k → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) {Mb ε : ℝ} (hε : 0 < ε)
    (hfM : ∀ i y, |f i y| ≤ Mb) (hgM : ∀ i y, |g i y| ≤ Mb) (hfg : ∀ i y, |f i y - g i y| ≤ ε) :
    |M k A f - M k A g| ≤ momentLipConst d k A Mb * ε := by
  refine le_of_tendsto ((continuous_abs.tendsto _).comp ((hM k A f hf hA).sub (hM k A g hg hA))) ?_
  filter_upwards [hφ.eventually_ge_atTop 2] with m hm
  exact latticeMoment_sub_le hd hm A f g hε hfM hgM hfg

lemma supportedIn_translate {B : ℝ} {h : (Fin d → ℝ) → ℝ} (hs : SupportedIn B h)
    (v : Fin d → ℝ) : SupportedIn (B + ∑ j, |v j|) (fun z => h (z - v)) := fun z hz j => by
  have h1 := hs _ hz j
  have hv' : |v j| ≤ ∑ j, |v j| :=
    Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  simp only [Pi.sub_apply] at h1
  calc |z j| = |(z j - v j) + v j| := by ring_nf
    _ ≤ |z j - v j| + |v j| := abs_add_le _ _
    _ ≤ _ := by linarith

variable {R : SiteReflection d} {ρ : RealReflection R}

open Classical in
theorem CMono.box_shift_le (a : CMono ρ) (v : Fin d → ℝ) (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v)) :
    (CMono.shift v hv a).box ≤ a.box + ⌈∑ j, |v j|⌉₊ := by
  have h : Nat.find (CMono.shift v hv a).bdd ≤ Nat.find a.bdd + ⌈∑ j, |v j|⌉₊ := by
    refine Nat.find_min' _ fun i => ?_
    refine (supportedIn_translate (Nat.find_spec a.bdd i) v).mono ?_
    have := Nat.le_ceil (∑ j, |v j|)
    push_cast
    linarith
  simp only [CMono.box]
  omega

lemma ceil_le_one_of_lt {x : ℝ} (hx : x < 1) : ⌈x⌉₊ ≤ 1 :=
  Nat.ceil_le.2 (by exact_mod_cast hx.le)

/-- **The kernel of slightly translated monomials is close to the kernel**: an explicit modulus
from the uniform continuity `hδ` of the tests and the limit Lipschitz bound. -/
theorem abs_cKernel_shift_sub_le (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (a b : CMono ρ) {v v' : Fin d → ℝ}
    (hv : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v)) (hv' : ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + v'))
    {Mb η δ : ℝ} (hη : 0 < η)
    (hMb : ∀ i z, |Fin.append (fun i => a.f i ∘ ρ.τ) b.f i z| ≤ Mb)
    (hδ : ∀ i z y, ‖y‖ < δ →
      |Fin.append (fun i => a.f i ∘ ρ.τ) b.f i (z - y) - Fin.append (fun i => a.f i ∘ ρ.τ) b.f i z|
        ≤ η)
    (h1 : ∑ j, |v j| < 1) (h1' : ∑ j, |v' j| < 1) (hτv : ‖ρ.τ v‖ < δ) (hv'δ : ‖v'‖ < δ) :
    |cKernel M ρ (CMono.shift v hv a) (CMono.shift v' hv' b) - cKernel M ρ a b| ≤
      momentLipConst d (a.k + b.k)
        (Fin.append (fun _ : Fin a.k => a.box + 1) (fun _ : Fin b.k => b.box + 1)) Mb * η := by
  set a' := CMono.shift v hv a
  set b' := CMono.shift v' hv' b
  set N : Fin (a.k + b.k) → ℕ :=
    Fin.append (fun _ : Fin a.k => a.box + 1) (fun _ : Fin b.k => b.box + 1)
  set AL : Fin (a.k + b.k) → ℕ :=
    Fin.append (fun _ : Fin a.k => a'.box) (fun _ : Fin b.k => b'.box)
  set A0 : Fin (a.k + b.k) → ℕ := Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box)
  set TL : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ :=
    Fin.append (fun i z => a.f i (ρ.τ z - v)) (fun i z => b.f i (z - v'))
  set H : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ := Fin.append (fun i => a.f i ∘ ρ.τ) b.f
  have hAL : ∀ i, AL i ≤ N i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [AL, N, Fin.append_left]
      have : a'.box ≤ a.box + ⌈∑ j, |v j|⌉₊ := CMono.box_shift_le a v hv
      have := ceil_le_one_of_lt h1
      omega
    · simp only [AL, N, Fin.append_right]
      have : b'.box ≤ b.box + ⌈∑ j, |v' j|⌉₊ := CMono.box_shift_le b v' hv'
      have := ceil_le_one_of_lt h1'
      omega
  have hA0 : ∀ i, A0 i ≤ N i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [A0, N, Fin.append_left]; omega
    · simp only [A0, N, Fin.append_right]; omega
  have hslot : ∀ i, ∃ y, ‖y‖ < δ ∧ TL i = fun z => H i (z - y) := by
    intro i
    refine Fin.addCases (fun i => ⟨ρ.τ v, hτv, ?_⟩) (fun i => ⟨v', hv'δ, ?_⟩) i
    · funext z
      simp only [TL, H, Fin.append_left, Function.comp_apply]
      rw [F.τsub, F.τinv]
    · funext z
      simp only [TL, H, Fin.append_right]
  have e1 : cKernel M ρ a' b' = M (a.k + b.k) N TL :=
    hM.box_indep hφ hAL (cfg_one a' b') (cfg_cont a' b') (cfg_supp F.τbox a' b')
  have e0 : cKernel M ρ a b = M (a.k + b.k) N H :=
    hM.box_indep hφ hA0 (cfg_one a b) (cfg_cont a b) (cfg_supp F.τbox a b)
  rw [e1, e0]
  have hN1 : ∀ i, 1 ≤ N i := fun i => (cfg_one a b i).trans (hA0 i)
  refine hM.sub_le hd hφ N hN1 TL H (cfg_cont a' b') (cfg_cont a b) hη (fun i z => ?_) hMb
    (fun i z => ?_)
  · obtain ⟨y, -, hy⟩ := hslot i
    rw [hy]; exact hMb i _
  · obtain ⟨y, hyδ, hy⟩ := hslot i
    rw [hy]; exact hδ i z y hyδ

/-- **The reflection kernel is continuous in the translations at `0`.** -/
theorem tendsto_cKernel_shift (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (a b : CMono ρ) (u u' : Fin d → ℝ)
    (hu : ∀ t : ℝ≥0, ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • u))
    (hu' : ∀ t : ℝ≥0, ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • u')) :
    Tendsto (fun t : ℝ≥0 => cKernel M ρ (CMono.shift ((t : ℝ) • u) (hu t) a)
      (CMono.shift ((t : ℝ) • u') (hu' t) b)) (𝓝 0) (𝓝 (cKernel M ρ a b)) := by
  set H : Fin (a.k + b.k) → (Fin d → ℝ) → ℝ := Fin.append (fun i => a.f i ∘ ρ.τ) b.f
  have hHs := cfg_supp F.τbox a b
  have hHc := cfg_cont a b
  set B : ℝ := ∑ i, ((Fin.append (fun _ : Fin a.k => a.box) (fun _ : Fin b.k => b.box) i : ℕ) : ℝ)
  have hHB : ∀ i, SupportedIn B (H i) := fun i => (hHs i).mono
    (Finset.single_le_sum (f := fun i => ((Fin.append (fun _ : Fin a.k => a.box)
      (fun _ : Fin b.k => b.box) i : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
  have hcs : ∀ i, HasCompactSupport (H i) := fun i =>
    HasCompactSupport.intro (isCompact_cube B) fun z hz => by
      by_contra hne
      exact hz (mem_cube_of_abs_le (hHB i z hne))
  choose Cb hCb using fun i => (hHc i).bounded_above_of_compact_support (hcs i)
  set Mb := ∑ i, |Cb i|
  have hMb : ∀ i z, |H i z| ≤ Mb := fun i z => by
    have h := hCb i z
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |Cb j|) (fun j _ => abs_nonneg _) (mem_univ i)))
  set HF : (Fin d → ℝ) → (Fin (a.k + b.k) → ℝ) := fun z i => H i z
  have hFcs : HasCompactSupport HF :=
    HasCompactSupport.intro (isCompact_cube B) fun z hz => by
      funext i
      by_contra hne
      exact hz (mem_cube_of_abs_le (hHB i z hne))
  have hUC : UniformContinuous HF := hFcs.uniformContinuous_of_continuous (continuous_pi hHc)
  set L := momentLipConst d (a.k + b.k)
    (Fin.append (fun _ : Fin a.k => a.box + 1) (fun _ : Fin b.k => b.box + 1)) Mb
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (2 * (|L| + 1))
  have hη : 0 < η := by positivity
  have hLη : L * η < ε := by
    have h1 : L * η ≤ |L| * η := mul_le_mul_of_nonneg_right (le_abs_self _) hη.le
    have h2 : |L| * η < ε := by
      rw [show |L| * η = ε * (|L| / (2 * (|L| + 1))) by simp only [η]; ring]
      have : |L| / (2 * (|L| + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [abs_nonneg L]
      nlinarith
    linarith
  obtain ⟨δ, hδ, hδη⟩ := Metric.uniformContinuous_iff.mp hUC η hη
  have hδ' : ∀ i z y, ‖y‖ < δ → |H i (z - y) - H i z| ≤ η := fun i z y hy => by
    have hdist : dist (z - y) z < δ := by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have h := hδη hdist
    have := dist_le_pi_dist (HF (z - y)) (HF z) i
    rw [Real.dist_eq] at this
    exact this.trans h.le
  have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 0) (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).trans (by simp)
  have hw : ∀ w : Fin d → ℝ, Tendsto (fun t : ℝ≥0 => (t : ℝ) • w) (𝓝 0) (𝓝 0) := fun w => by
    simpa using hc.smul_const w
  have hsum : ∀ w : Fin d → ℝ, ∀ᶠ t : ℝ≥0 in 𝓝 0, ∑ j, |((t : ℝ) • w) j| < 1 := fun w => by
    have h0 : Tendsto (fun t : ℝ≥0 => ∑ j, |((t : ℝ) • w) j|) (𝓝 0)
        (𝓝 (∑ j, |(0 : Fin d → ℝ) j|)) :=
      ((continuous_finsetSum _ fun j _ => (continuous_apply j).abs).tendsto 0).comp (hw w)
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at h0
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  have hball : ∀ w : Fin d → ℝ, ∀ᶠ t : ℝ≥0 in 𝓝 0, ‖(t : ℝ) • w‖ < δ := fun w => by
    have := (hw w).eventually (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [this] with t ht
    simpa [Metric.mem_ball, dist_zero_right] using ht
  filter_upwards [hsum u, hsum u', hball (ρ.τ u), hball u'] with t h1 h1' h2 h2'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_cKernel_shift_sub_le hd hφ hM F a b (hu t) (hu' t) hη hMb hδ' h1 h1'
    (by rwa [F.τsmul]) h2') hLη

/-! ## Strong continuity of the time shift -/

namespace KernelSpace

variable {ι : Type*} {K : ι → ι → ℝ}

lemma tendsto_form {α : Type*} {l : Filter α} {Kt : α → ι → ι → ℝ}
    (h : ∀ a b, Tendsto (fun s => Kt s a b) l (𝓝 (K a b))) (x y : ι →₀ ℂ) :
    Tendsto (fun s => form (Kt s) x y) l (𝓝 (form K x y)) := by
  unfold form Finsupp.sum
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (h a b))

end KernelSpace

open KernelSpace

variable (F : ShiftFrame ρ) (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
  [Fact (IsPSDKernel (cKernel M ρ))]

/-- **The time shift is strongly continuous at `0`** (rung M2c). -/
theorem timeShift_tendsto (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (x : KernelSpace (cKernel M ρ)) :
    Tendsto (fun t => timeShift F M t x) (𝓝 0) (𝓝 x) := by
  have h0 : ∀ t : ℝ≥0, ∀ z, 0 ≤ ρ.L z → 0 ≤ ρ.L (z + (t : ℝ) • (0 : Fin d → ℝ)) :=
    fun t z hz => by simpa using hz
  have hid : ∀ (t : ℝ≥0) (b : CMono ρ), CMono.shift ((t : ℝ) • (0 : Fin d → ℝ)) (h0 t) b = b :=
    fun t b => by
      rw [CMono.shift_congr (w := 0) (by simp) _ (fun z hz => by simpa using hz), CMono.shift_zero]
  have h11 : ∀ a b, Tendsto (fun t : ℝ≥0 =>
      cKernel M ρ (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a)
      (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) b)) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b =>
    tendsto_cKernel_shift hd hφ hM F a b _ _ F.time_ok F.time_ok
  have h10 : ∀ a b, Tendsto (fun t : ℝ≥0 =>
      cKernel M ρ (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a)
      b) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b => by
    have := tendsto_cKernel_shift hd hφ hM F a b _ _ F.time_ok h0
    simpa only [hid] using this
  have h01 : ∀ a b, Tendsto (fun t : ℝ≥0 => cKernel M ρ a
      (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) b)) (𝓝 0) (𝓝 (cKernel M ρ a b)) := fun a b => by
    have := tendsto_cKernel_shift hd hφ hM F a b _ _ h0 F.time_ok
    simpa only [hid] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ t, ‖timeShift F M t x - x‖ ^ 2 =
      (form (fun a b => cKernel M ρ (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a)
          (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) b)) x.coeff x.coeff -
        form (fun a b => cKernel M ρ (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a) b)
          x.coeff x.coeff -
        (form (fun a b => cKernel M ρ a (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) b))
          x.coeff x.coeff - form (cKernel M ρ) x.coeff x.coeff)).re := by
    intro t
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      timeShift, inner_reindex_reindex, inner_reindex_left, inner_reindex_right, inner_def]
    rfl
  have hsq : Tendsto (fun t => ‖timeShift F M t x - x‖ ^ 2) (𝓝 0) (𝓝 0) := by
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

/-! ## The transfer operator of the critical Ising continuum limit -/

/-- **The reflection-positive time semigroup of a moment limit**, with no further input. -/
noncomputable def osSemigroup' (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) : RPSemigroup (KernelSpace (cKernel M ρ)) :=
  osSemigroup F M hd hφ hM (fun x => ⟨_, timeShift_bounded F M hd hφ hM x⟩)
    (timeShift_tendsto F M hd hφ hM)

theorem osSemigroup'_P (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (t : ℝ≥0) : (osSemigroup' F M hd hφ hM).P t = timeShift F M t :=
  rfl

/-- **The transfer operator `S = e^{-H}` of a moment limit**: a positive contraction of the OS
Hilbert space. -/
theorem transferS_spec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) :
    0 ≤ transferS M (osSemigroup' F M hd hφ hM) ∧ ‖transferS M (osSemigroup' F M hd hφ hM)‖ ≤ 1 ∧
      ∀ y, Commute (transferS M (osSemigroup' F M hd hφ hM)) (tanU F M hd hφ hM y) ∧
        ∀ w, ‖tanU F M hd hφ hM y w‖ ≤ ‖w‖ :=
  ⟨transferS_nonneg _ _, norm_transferS_le _ _, fun y =>
    ⟨commute_transferS_tanU F M hd hφ hM _ _ y, norm_tanU_apply_le F M hd hφ hM y⟩⟩

/-- The transfer operator of the critical Ising continuum limit in a frame. -/
noncomputable def isingS [MomentScales d] [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))] :
    KernelHilbert (cKernel (isingMoment hd.out) ρ) →L[ℂ]
      KernelHilbert (cKernel (isingMoment hd.out) ρ) :=
  transferS _ (osSemigroup' F _ hd.out (tendsto_isingSubseq _) (isMomentLimit_isingMoment _))

/-- The tangential translations of the critical Ising continuum limit in a frame. -/
noncomputable def isingU [MomentScales d] [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))] (y : ℝ) :
    KernelHilbert (cKernel (isingMoment hd.out) ρ) →L[ℂ]
      KernelHilbert (cKernel (isingMoment hd.out) ρ) :=
  tanU F _ hd.out (tendsto_isingSubseq _) (isMomentLimit_isingMoment _) y

/-- **The operator inputs `S`, `U` of `eq_one_of_tests` for the critical Ising continuum limit**:
`0 ≤ S`, `‖S‖ ≤ 1`, `S` commutes with every `U(y)`, and every `U(y)` is a contraction. -/
theorem isingS_isingU_spec [MomentScales d] [hd : Fact (2 < d)] (F : ShiftFrame ρ)
    [Fact (IsPSDKernel (cKernel (isingMoment hd.out) ρ))] :
    0 ≤ isingS F ∧ ‖isingS F‖ ≤ 1 ∧ (∀ y, Commute (isingS F) (isingU F y)) ∧
      ∀ y w, ‖isingU F y w‖ ≤ ‖w‖ := by
  obtain ⟨h1, h2, h3⟩ := transferS_spec F _ hd.out (tendsto_isingSubseq _)
    (isMomentLimit_isingMoment _)
  exact ⟨h1, h2, fun y => (h3 y).1, fun y => (h3 y).2⟩

end StatMech.Ising.Scaling.Transfer
