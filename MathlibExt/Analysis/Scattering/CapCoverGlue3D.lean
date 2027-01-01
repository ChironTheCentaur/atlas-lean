/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverSplit3D

/-!
# Gluing the cap potentials around a level sphere (`CapSplit.glue`)

This file completes the cap-cover gluing field `CapSplit.glue` of `GlobalTensorRigidity3D` for
every smooth curved metric `G` and every shell class family `Kof` exported by
`ShellRestCurved3D.exists_kof`:

* `shellBdry_finset_sum`, `finset_sum_cutE_eq`: a finite sum of `C¹`-cut `shellBdry` potentials
  remains in `shellBdry`, and equals a local potential `u₀` wherever the cutoffs form a partition
  of unity and every overlapping potential agrees with `u₀`.
* `exists_pou_coneP`: builds a globally `C¹` partition of unity on an open annulus `a₀ < ‖z‖ < b₀`
  subordinate to a finite cover of cone-annuli `coneP u γ₂ a₂ b₂`, using squared cutoffs from
  `CapCoverRotations3D.exists_cutoff_coneP` plus radial inner/outer bump guards.
* `glue_cone_layer`: glues per-direction potentials on `coneP u γ₂ a₂ b₂` over a finite cover via
  `CapCoverSplit3D.agree_on_overlap` (on preconnected cone overlaps anchored in `Ω_σ`) and
  `exists_pou_coneP`, producing a single `D.bdry` field `v₂` with `g = D.ds v₂` a.e. on `Ω_{a₀}`
  and `v₂ = 0` a.e. on `Ω_σ`.
* `ηcap`, `ηcap_pos`, `glue_caps`: discharges `CapSplit.glue` (splitting into `R₀ ≤ σ - depth`
  via `CapCoverSplit3D.glue_of_le`, `σ ≤ R₀` with caps at `r = σ`, and `σ - depth < R₀ < σ` with
  caps at `r = R₀`).

No mathematical novelty is claimed; this is gluing bookkeeping around Stefanov–Uhlmann–Vasy
(J. Amer. Math. Soc. 31 (2018), arXiv:1702.03638).
-/

open Set Filter Topology MeasureTheory Metric Finset

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverGlue3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D e)
open MathlibExt.Analysis.Scattering.UCOnTau3D (EField shellXt omega_shell isOpen_omega_shell)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
  (ShellData shellBdry shellBdry_zero shellBdry_add cutE shellBdry_cutoff dsE dsE_congr_pt)
open MathlibExt.Analysis.Scattering.CapCoverCones3D
  (cone coneP isOpen_coneP smul_mem_cone isPreconnected_coneP_inter)
open MathlibExt.Analysis.Scattering.CapCoverRotations3D
  (rotTo rotTo_e0 exists_level_dirs exists_cutoff_coneP)
open MathlibExt.Analysis.Scattering.CapCoverGeom3D (slope pieceOf)
open MathlibExt.Analysis.Scattering.CapCoverDepth3D
  (rho depth depth_pos depth_le_eighth depth_le_lateral depth_le_gap
    le_sub_depth_of_rho_pos mem_class_R₀_of_rho_nonpos)
open MathlibExt.Analysis.Scattering.CapCoverSplit3D
  (capOK caps mkCap s₀_pos_of capOK_mkCap ds_zero glue_of_le agree_on_overlap)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)

/-! ## Finite sums of `cutE` and `shellBdry` -/

section CutSum

/-- A finite sum of `shellBdry` fields stays in `shellBdry`. -/
theorem shellBdry_finset_sum {ι : Type*} {M U : Set E3} (s : Finset ι)
    {u : ι → E3 → EField} (hu : ∀ i ∈ s, shellBdry M U (u i)) :
    shellBdry M U (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact shellBdry_zero M U
  | @insert a t ha ih =>
      have h1 : shellBdry M U (u a) := hu a (mem_insert_self a t)
      have h2 : shellBdry M U (fun z => ∑ i ∈ t, u i z) :=
        ih fun i hi => hu i (mem_insert_of_mem hi)
      have heq : (fun z => ∑ i ∈ insert a t, u i z) = u a + fun z => ∑ i ∈ t, u i z := by
        funext z
        simp [Finset.sum_insert ha]
      rw [heq]
      exact shellBdry_add h1 h2

/-- `cutE φ u z = 0` outside the topological support of `φ`. -/
theorem cutE_eq_zero_of_notMem_tsupport {φ : E3 → ℝ} {u : E3 → EField} {z : E3}
    (hz : z ∉ tsupport φ) : cutE φ u z = 0 := by
  have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h2 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  apply Prod.ext
  · ext v
    simp only [cutE, h1, Prod.fst_zero, smul_apply, zero_apply, zero_smul]
  · ext v w
    simp only [cutE, h1, h2, Prod.snd_zero, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, add_zero]

/-- `cutE φ u z = 0` whenever `u z = 0`. -/
theorem cutE_eq_zero_of_field_zero {φ : E3 → ℝ} {u : E3 → EField} {z : E3} (hz : u z = 0) :
    cutE φ u z = 0 := by
  apply Prod.ext
  · ext v
    simp only [cutE, hz, Prod.fst_zero, smul_apply, zero_apply, smul_zero]
  · ext v w
    simp only [cutE, hz, Prod.snd_zero, Prod.fst_zero, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, zero_apply, smul_zero, add_zero]

/-- **Partition-of-unity collapse for `cutE`**: on an open set `A` where `∑ i ∈ s, φ i = 1`, if
every field `u i` whose cutoff support contains `z` agrees with `u₀` at `z`, then
`∑ i ∈ s, cutE (φ i) (u i) z = u₀ z`. -/
theorem finset_sum_cutE_eq {ι : Type*} (s : Finset ι) {A : Set E3} (hA : IsOpen A)
    {φ : ι → E3 → ℝ} {u : ι → E3 → EField} {u₀ : E3 → EField} {z : E3} (hzA : z ∈ A)
    (hφ : ∀ i ∈ s, ContDiff ℝ 1 (φ i))
    (hsum : ∀ y ∈ A, ∑ i ∈ s, φ i y = 1)
    (hu : ∀ i ∈ s, z ∈ tsupport (φ i) → u i z = u₀ z) :
    (∑ i ∈ s, cutE (φ i) (u i) z) = u₀ z := by
  have hcongr : ∀ i ∈ s, cutE (φ i) (u i) z = cutE (φ i) u₀ z := by
    intro i hi
    by_cases hts : z ∈ tsupport (φ i)
    · simp only [cutE, hu i hi hts]
    · rw [cutE_eq_zero_of_notMem_tsupport hts, cutE_eq_zero_of_notMem_tsupport hts]
  rw [Finset.sum_congr rfl hcongr]
  have hdiff : ∀ i ∈ s, HasFDerivAt (φ i) (fderiv ℝ (φ i) z) z := fun i hi =>
    ((hφ i hi).differentiable one_ne_zero z).hasFDerivAt
  have hfd_sum : ∑ i ∈ s, fderiv ℝ (φ i) z = 0 := by
    have h1 : HasFDerivAt (fun y => ∑ i ∈ s, φ i y) (∑ i ∈ s, fderiv ℝ (φ i) z) z :=
      HasFDerivAt.fun_sum hdiff
    have hev : (fun y => ∑ i ∈ s, φ i y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hA.mem_nhds hzA] with y hy
      exact hsum y hy
    rw [← h1.fderiv, hev.fderiv_eq, fderiv_const_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [cutE, ← Finset.sum_smul, hsum z hzA, one_smul]
  · rw [Prod.snd_sum]
    simp only [cutE, Finset.sum_add_distrib, ← Finset.sum_smul, hsum z hzA, one_smul]
    have hsmul :
        (∑ i ∈ s, (fderiv ℝ (φ i) z).smulRight (u₀ z).1) =
          (∑ i ∈ s, fderiv ℝ (φ i) z).smulRight (u₀ z).1 := by
      ext v w
      simp [ContinuousLinearMap.smulRight_apply, Finset.sum_smul]
    rw [hsmul, hfd_sum]
    ext v w
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, add_zero]

end CutSum

/-! ## Smooth partition of unity subordinate to a finite cone-annulus cover -/

section POU

/-- `z ↦ (f ‖z‖)²` is `C¹` on `E3` for a bump `f` centered at `0` with `0 < f.rIn`. -/
lemma contDiff_radialBump_sq {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ContDiff ℝ 1 (fun z : E3 => ((⟨rIn, rOut, hIn, hOut⟩ : ContDiffBump (0 : ℝ)) ‖z‖) ^ 2) := by
  let f : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hIn, hOut⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : (fun y : E3 => (f ‖y‖) ^ 2) =ᶠ[𝓝 (0 : E3)] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hIn] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h1 : f ‖y‖ = 1 := f.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg y)]
        exact hy.le)
      rw [h1, one_pow]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact ((f.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).pow 2)

/-- `z ↦ (1 - f ‖z‖)²` is `C¹` on `E3` for a bump `f` centered at `0` with `0 < f.rIn`. -/
lemma contDiff_one_sub_radialBump_sq {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ContDiff ℝ 1
      (fun z : E3 => (1 - (⟨rIn, rOut, hIn, hOut⟩ : ContDiffBump (0 : ℝ)) ‖z‖) ^ 2) := by
  let f : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hIn, hOut⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : (fun y : E3 => (1 - f ‖y‖) ^ 2) =ᶠ[𝓝 (0 : E3)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hIn] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h1 : f ‖y‖ = 1 := f.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg y)]
        exact hy.le)
      simp [h1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact ((contDiffAt_const.sub (f.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz))).pow 2)

/-- **Smooth partition of unity on an open annulus**, subordinate to finitely many cone-annuli
`coneP u γ₂ a₂ b₂` (`u ∈ s`) whose inner cone-annuli `coneP u γ₁ a₁ b₁` cover
`{a₁ < ‖z‖ < b₁}`. -/
theorem exists_pou_coneP {s : Finset E3} (hs1 : ∀ u ∈ s, ‖u‖ = 1)
    {γ₂ γ₁ a₂ a₁ a₀ b₀ b₁ b₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hγ : γ₂ < γ₁) (hγ1 : γ₁ ≤ 1)
    (ha₂ : 0 < a₂) (ha₁ : a₂ < a₁) (ha₀ : a₁ < a₀) (hab₀ : a₀ < b₀) (hb₁ : b₀ < b₁)
    (hb₂ : b₁ < b₂)
    (hcov : {z : E3 | a₁ < ‖z‖ ∧ ‖z‖ < b₁} ⊆ ⋃ u ∈ s, coneP u γ₁ a₁ b₁) :
    ∃ φ : E3 → E3 → ℝ,
      (∀ u ∈ s, ContDiff ℝ 1 (φ u)) ∧
      (∀ u ∈ s, tsupport (φ u) ⊆ coneP u γ₂ a₂ b₂) ∧
      (∀ z : E3, a₀ < ‖z‖ → ‖z‖ < b₀ → ∑ u ∈ s, φ u z = 1) := by
  classical
  have hcut : ∀ u ∈ s, ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ coneP u γ₂ a₂ b₂ ∧ ∀ z ∈ coneP u γ₁ a₁ b₁, χ =ᶠ[𝓝 z] fun _ => 1 :=
    fun u hu => exists_cutoff_coneP (hs1 u hu) hγ₂ hγ hγ1 ha₂.le ha₁ (by linarith) hb₂
  let ψ : E3 → E3 → ℝ := fun u => if hu : u ∈ s then (hcut u hu).choose else fun _ => 0
  have hψ_cd : ∀ u ∈ s, ContDiff ℝ 1 (ψ u) := fun u hu => by
    simp only [ψ, hu, ↓reduceDIte]; exact (hcut u hu).choose_spec.1
  have hψ_ts : ∀ u ∈ s, tsupport (ψ u) ⊆ coneP u γ₂ a₂ b₂ := fun u hu => by
    simp only [ψ, hu, ↓reduceDIte]; exact (hcut u hu).choose_spec.2.2.1
  have hψ_one : ∀ u ∈ s, ∀ z ∈ coneP u γ₁ a₁ b₁, ψ u z = 1 := fun u hu z hz => by
    simp only [ψ, hu, ↓reduceDIte]
    exact ((hcut u hu).choose_spec.2.2.2 z hz).eq_of_nhds
  let fBot : ContDiffBump (0 : ℝ) := ⟨a₁, a₀, by linarith, ha₀⟩
  let fTop : ContDiffBump (0 : ℝ) := ⟨b₀, b₁, by linarith, hb₁⟩
  let ψBot : E3 → ℝ := fun z => (fBot ‖z‖) ^ 2
  let ψTop : E3 → ℝ := fun z => (1 - fTop ‖z‖) ^ 2
  have hBot_cd : ContDiff ℝ 1 ψBot := contDiff_radialBump_sq (by linarith) ha₀
  have hTop_cd : ContDiff ℝ 1 ψTop := contDiff_one_sub_radialBump_sq (by linarith) hb₁
  let S : E3 → ℝ := fun z => ψBot z + ψTop z + ∑ u ∈ s, (ψ u z) ^ 2
  have hS_cd : ContDiff ℝ 1 S :=
    (hBot_cd.add hTop_cd).add (ContDiff.sum fun u hu => (hψ_cd u hu).pow 2)
  have hS_pos : ∀ z : E3, 0 < S z := by
    intro z
    have hsum0 : 0 ≤ ∑ u ∈ s, (ψ u z) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    have hb0 : 0 ≤ ψBot z := sq_nonneg _
    have ht0 : 0 ≤ ψTop z := sq_nonneg _
    by_cases hlo : ‖z‖ ≤ a₁
    · have h1 : fBot ‖z‖ = 1 := fBot.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
        exact hlo)
      have hB1 : ψBot z = 1 := by simp [ψBot, h1]
      linarith
    · by_cases hhi : b₁ ≤ ‖z‖
      · have h0 : fTop ‖z‖ = 0 := fTop.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
          exact hhi)
        have hT1 : ψTop z = 1 := by simp [ψTop, h0]
        linarith
      · have hmem : z ∈ {y : E3 | a₁ < ‖y‖ ∧ ‖y‖ < b₁} := ⟨not_le.1 hlo, not_le.1 hhi⟩
        obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 (hcov hmem)
        have h1 : (ψ u z) ^ 2 = 1 := by rw [hψ_one u hu z hzu, one_pow]
        have hle : (ψ u z) ^ 2 ≤ ∑ v ∈ s, (ψ v z) ^ 2 :=
          Finset.single_le_sum (fun v _ => sq_nonneg (ψ v z)) hu
        linarith
  let φ : E3 → E3 → ℝ := fun u z => (ψ u z) ^ 2 / S z
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro u hu
    exact ((hψ_cd u hu).pow 2).div hS_cd (fun z => (hS_pos z).ne')
  · intro u hu
    have hsub : Function.support (φ u) ⊆ Function.support (ψ u) := by
      intro z hz
      simp only [Function.mem_support, φ] at hz ⊢
      intro h0
      exact hz (by simp [h0])
    exact (closure_mono hsub).trans (hψ_ts u hu)
  · intro z ha hbz
    have hB0 : ψBot z = 0 := by
      have : fBot ‖z‖ = 0 := fBot.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
        exact ha.le)
      simp [ψBot, this]
    have hT0 : ψTop z = 0 := by
      have : fTop ‖z‖ = 1 := fTop.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
        exact hbz.le)
      simp [ψTop, this]
    have hSeq : S z = ∑ u ∈ s, (ψ u z) ^ 2 := by simp [S, hB0, hT0]
    have hSne : S z ≠ 0 := (hS_pos z).ne'
    simp only [φ, ← Finset.sum_div, ← hSeq, div_self hSne]

end POU

/-! ## Gluing one annular layer from per-direction cone potentials -/

section LayerGlue

/-- **Core annular gluing.** Given a smooth metric `G`, shell data `D`, radii
`0 < a₂ < a₀ < σ < b₂ < R`, cone aperture `0 < γ₂ < 1`, and a `D.bdry` potential of `g` on
`coneP u γ₂ a₂ b₂` vanishing on `Ω_σ ∩ coneP u γ₂ a₂ b₂` for every unit direction `u`: there is
a single `D.bdry` potential `v₂` of `g` on `Ω_{a₀}` vanishing a.e. on `Ω_σ`. -/
theorem glue_cone_layer {R : ℝ} {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    (D : ShellData R G) {a₂ a₀ σ b₂ γ₂ : ℝ} (ha₂ : 0 < a₂) (ha₀ : a₂ < a₀) (hσ : a₀ < σ)
    (hb₂ : σ < b₂) (hbR : b₂ < R) (hγ₂ : 0 < γ₂) (hγ₂1 : γ₂ < 1) {g : E3 → Sym6}
    (hΩ : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0)
    (hdir : ∀ u : E3, ‖u‖ = 1 → ∃ w : E3 → EField, D.bdry w ∧
      (∀ᵐ z ∂volume, z ∈ coneP u γ₂ a₂ b₂ → g z = D.ds w z) ∧
      ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ coneP u γ₂ a₂ b₂ → w z = 0) :
    ∃ v₂ : E3 → EField, D.bdry v₂ ∧
      (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) a₀ → g z = D.ds v₂ z) ∧
      ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → v₂ z = 0 := by
  classical
  set a₁ := (a₂ + a₀) / 2 with ha₁_def
  set b₀ := (σ + b₂) / 2 with hb₀_def
  set b₁ := (b₀ + b₂) / 2 with hb₁_def
  set γ₁ := (γ₂ + 1) / 2 with hγ₁_def
  have ha₁ : a₂ < a₁ := by linarith
  have ha₁0 : a₁ < a₀ := by linarith
  have hσb₀ : σ < b₀ := by linarith
  have hb₀1 : b₀ < b₁ := by linarith
  have hb₁2 : b₁ < b₂ := by linarith
  have hγ : γ₂ < γ₁ := by linarith
  have hγ1 : γ₁ < 1 := by linarith
  obtain ⟨s, hs1, hcov⟩ := exists_level_dirs hγ1 (a := a₁) (b := b₁) (by linarith)
  obtain ⟨φ, hφ_cd, hφ_ts, hφ_sum⟩ := exists_pou_coneP hs1 hγ₂.le hγ hγ1.le ha₂ ha₁ ha₁0
    (by linarith) hb₀1 hb₁2 hcov
  -- Pick one potential per direction in `s`
  let uf : E3 → E3 → EField := fun u => if hu : u ∈ s then (hdir u (hs1 u hu)).choose else 0
  have huf_bdry : ∀ u ∈ s, D.bdry (uf u) := fun u hu => by
    simp only [uf, hu, ↓reduceDIte]; exact (hdir u (hs1 u hu)).choose_spec.1
  have huf_pot : ∀ u ∈ s, ∀ᵐ z ∂volume, z ∈ coneP u γ₂ a₂ b₂ → g z = D.ds (uf u) z :=
    fun u hu => by simp only [uf, hu, ↓reduceDIte]; exact (hdir u (hs1 u hu)).choose_spec.2.1
  have huf_col : ∀ u ∈ s, ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ coneP u γ₂ a₂ b₂ → uf u z = 0 :=
    fun u hu => by simp only [uf, hu, ↓reduceDIte]; exact (hdir u (hs1 u hu)).choose_spec.2.2
  -- Pairwise agreement on cone overlaps via `agree_on_overlap`
  have hpair : ∀ u₁ ∈ s, ∀ u₂ ∈ s,
      ∀ᵐ z ∂volume, z ∈ coneP u₁ γ₂ a₂ b₂ ∩ coneP u₂ γ₂ a₂ b₂ → uf u₁ z = uf u₂ z := by
    intro u₁ hu₁ u₂ hu₂
    set U := coneP u₁ γ₂ a₂ b₂ ∩ coneP u₂ γ₂ a₂ b₂
    rcases U.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · exact Filter.Eventually.of_forall fun z hz => absurd (hemp ▸ hz) (Set.notMem_empty z)
    have hUopen : IsOpen U := (isOpen_coneP _ _ _ _).inter (isOpen_coneP _ _ _ _)
    have hUconn : IsPreconnected U := isPreconnected_coneP_inter hγ₂.le ha₂.le
    have hUball : U ⊆ ball 0 R := fun z hz => by
      rw [mem_ball, dist_zero_right]
      exact hz.1.1.2.trans hbR
    have heq : ∀ᵐ z ∂volume, z ∈ U → dsE G (uf u₁) z = dsE G (uf u₂) z := by
      filter_upwards [huf_pot u₁ hu₁, huf_pot u₂ hu₂] with z h1 h2 hz
      have e1 : g z = dsE G (uf u₁) z := h1 hz.1
      have e2 : g z = dsE G (uf u₂) z := h2 hz.2
      exact e1.symm.trans e2
    set W := U ∩ Omega (shellXt R) σ
    have hσ0 : 0 ≤ σ := by linarith
    have hWo : IsOpen W := hUopen.inter (isOpen_omega_shell hσ0)
    have hWne : W.Nonempty := by
      have hz₀n : 0 < ‖z₀‖ := ha₂.trans hz₀.1.1.1
      have ht : 0 < b₀ / ‖z₀‖ := div_pos (by linarith) hz₀n
      set w := (b₀ / ‖z₀‖) • z₀
      have hwn : ‖w‖ = b₀ := by
        simp only [w, norm_smul, Real.norm_of_nonneg ht.le]
        exact div_mul_cancel₀ b₀ hz₀n.ne'
      refine ⟨w, ⟨⟨⟨?_, ?_⟩, smul_mem_cone hz₀.1.2 ht⟩, ⟨⟨?_, ?_⟩, smul_mem_cone hz₀.2.2 ht⟩⟩, ?_⟩
      · rw [hwn]; linarith
      · rw [hwn]; linarith
      · rw [hwn]; linarith
      · rw [hwn]; linarith
      · rw [omega_shell hσ0]
        exact ⟨by rw [hwn]; exact hσb₀, by rw [hwn]; linarith⟩
    have hW : ∀ᵐ z ∂volume, z ∈ W → uf u₁ z = uf u₂ z := by
      filter_upwards [huf_col u₁ hu₁, huf_col u₂ hu₂] with z h1 h2 hz
      rw [h1 ⟨hz.2, hz.1.1⟩, h2 ⟨hz.2, hz.1.2⟩]
    exact agree_on_overlap hG hUopen hUconn hUball (huf_bdry u₁ hu₁) (huf_bdry u₂ hu₂) heq
      hWo inter_subset_left hWne hW
  -- Assemble the glued potential
  let v₂ : E3 → EField := fun z => ∑ u ∈ s, cutE (φ u) (uf u) z
  have hv₂_bdry : D.bdry v₂ :=
    shellBdry_finset_sum s fun u hu =>
      shellBdry_cutoff Metric.isOpen_ball (hφ_cd u hu).contDiffOn (huf_bdry u hu)
  -- `v₂ = 0` a.e. on `Ω_σ`
  have hcol_all : ∀ᵐ z ∂volume, ∀ u ∈ s, z ∈ Omega (shellXt R) σ ∩ coneP u γ₂ a₂ b₂ → uf u z = 0 :=
    (ae_ball_iff s.countable_toSet).2 huf_col
  have hv₂_zero : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → v₂ z = 0 := by
    filter_upwards [hcol_all] with z hz hzΩ
    refine Finset.sum_eq_zero fun u hu => ?_
    by_cases hts : z ∈ tsupport (φ u)
    · exact cutE_eq_zero_of_field_zero (hz u hu ⟨hzΩ, hφ_ts u hu hts⟩)
    · exact cutE_eq_zero_of_notMem_tsupport hts
  -- `g = D.ds v₂` a.e. on `Ω_{a₀}`
  have hpot_all : ∀ᵐ z ∂volume, ∀ u ∈ s, z ∈ coneP u γ₂ a₂ b₂ → g z = D.ds (uf u) z :=
    (ae_ball_iff s.countable_toSet).2 huf_pot
  have hpair_all : ∀ᵐ z ∂volume, ∀ u₁ ∈ s, ∀ u₂ ∈ s,
      z ∈ coneP u₁ γ₂ a₂ b₂ ∩ coneP u₂ γ₂ a₂ b₂ → uf u₁ z = uf u₂ z :=
    (ae_ball_iff s.countable_toSet).2 fun u₁ hu₁ =>
      (ae_ball_iff s.countable_toSet).2 fun u₂ hu₂ => hpair u₁ hu₁ u₂ hu₂
  set A₀ : Set E3 := {z : E3 | a₀ < ‖z‖ ∧ ‖z‖ < b₀}
  have hA₀ : IsOpen A₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ha₀0 : 0 ≤ a₀ := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hv₂_pot : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) a₀ → g z = D.ds v₂ z := by
    filter_upwards [hΩ, hv₂_zero, hpot_all, hpair_all] with z hzΩ hv0 hpot hpr hzA
    rw [omega_shell ha₀0] at hzA
    rcases lt_or_ge σ ‖z‖ with hgt | hle
    · have hzσ : z ∈ Omega (shellXt R) σ := by
        rw [omega_shell hσ0]
        exact ⟨hgt, hzA.2⟩
      rw [hzΩ hzσ]
      have hds : D.ds v₂ z = D.ds 0 z := dsE_congr_pt G (w := 0) (hv0 hzσ)
      rw [hds, ds_zero]
    · have hzA₀ : z ∈ A₀ := ⟨hzA.1, hle.trans_lt hσb₀⟩
      have hzCov : z ∈ {y : E3 | a₁ < ‖y‖ ∧ ‖y‖ < b₁} := ⟨by linarith [hzA.1], by linarith [hzA₀.2]⟩
      obtain ⟨u₀, hu₀, hzu₀⟩ := mem_iUnion₂.1 (hcov hzCov)
      have hzu₀' : z ∈ coneP u₀ γ₂ a₂ b₂ := by
        refine ⟨⟨by linarith [hzu₀.1.1], by linarith [hzu₀.1.2]⟩, ?_⟩
        have h3 : γ₁ * ‖z‖ < inner ℝ u₀ z := hzu₀.2
        have hleγ : γ₂ * ‖z‖ ≤ γ₁ * ‖z‖ := mul_le_mul_of_nonneg_right hγ.le (norm_nonneg z)
        exact lt_of_le_of_lt hleγ h3
      have hv_eq : v₂ z = uf u₀ z :=
        finset_sum_cutE_eq s hA₀ hzA₀ hφ_cd (fun y hy => hφ_sum y hy.1 hy.2) fun u hu hts =>
          hpr u hu u₀ hu₀ ⟨hφ_ts u hu hts, hzu₀'⟩
      rw [hpot u₀ hu₀ hzu₀']
      exact (dsE_congr_pt G hv_eq).symm
  exact ⟨v₂, hv₂_bdry, hv₂_pot, hv₂_zero⟩

end LayerGlue

/-! ## `CapSplit.ηcap` and `CapSplit.glue` for the shell class family -/

section CapSplitGlue

/-- **Height ceiling `ηcap m`** for `CapSplit.glue`: ensures every direction cap `mkCap` satisfies
`capOK`, `slope c * η ≤ 1` (hence cone aperture `γ₂ ≥ 3/4 > 0`), and `r + l₂ η/4 < R`. -/
def ηcap (Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass) (d r₁ R₀ R l₂ : ℝ)
    (m : Fin 4 → ℝ) : ℝ :=
  if (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 then
    min (CapFieldBdry3D.ηKorn (Kof m))
      (min ((1 + d) * r₁ / 2)
        (min (4 * d * (R - m 3) / (1 + d))
          (min (2 * m 2) ((R - R₀) / (2 * l₂)))))
  else 1

theorem ηcap_pos (Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass) {d r₁ R₀ R l₂ : ℝ}
    (hd : 0 < d) (hr₁ : 0 < r₁) (hR : R₀ < R) (hl : 0 < l₂) (m : Fin 4 → ℝ) :
    0 < ηcap Kof d r₁ R₀ R l₂ m := by
  unfold ηcap
  split_ifs with h
  · have hK := CapFieldBdry3D.ηKorn_pos (Kof m)
    have hm2 := h.1 2
    have hRm3 : 0 < R - m 3 := by linarith [h.2]
    exact lt_min hK (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  · exact one_pos

/-- **`CapSplit.glue` for every smooth curved metric `G`** and every class family `Kof` with the
exports of `ShellRestCurved3D.exists_kof`. -/
theorem glue_caps {R : ℝ} {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) (D : ShellData R G)
    {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass}
    {Col : ℝ → Set E3} (hCol : ∀ σ, Col σ ⊆ Omega (shellXt R) σ)
    {Ucol : (Fin 4 → ℝ) → Set E3}
    {d τlo r₁ r₀ l₂ : ℝ} (hd : 0 < d) (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁)
    (hl : 0 < l₂) (hK : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      (Kof m).rhi = R - m 3 ∧ (Kof m).G = G ∧ (Kof m).l₂ = l₂ ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
        (Kof m).Mem O r d G (Ucol m) (shellXt R)) :
    ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → ∀ η, 0 < η → η ≤ ηcap Kof d r₁ D.R₀ R l₂ m →
      ∀ σ, (∃ x ∈ Icc r₀ ((D.R₀ + R) / 2) ×ˢ (univ : Set Unit), x.1 ≤ σ) →
      (∀ p, (σ, p) ∈ Icc r₀ ((D.R₀ + R) / 2) ×ˢ (univ : Set Unit) →
        σ ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m) →
      ∀ g : E3 → Sym6,
      (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
      (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
      (∀ c ∈ caps (Kof := Kof) G τlo D.R₀ R m η σ,
        ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ pieceOf c → g z = D.ds u z) ∧
          ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ pieceOf c → u z = 0) →
      ∃ v₂, D.bdry v₂ ∧
        (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) (σ - depth d r₁ D.R₀ R l₂ m η) → g z = D.ds v₂ z) ∧
        ∀ᵐ z ∂volume, z ∈ Col σ → v₂ z = 0 := by
  intro m hm η hη hηcap σ hlo hσ g hMz hΩ hcap
  set dep := depth d r₁ D.R₀ R l₂ m η
  have hdep_pos : 0 < dep := depth_pos D.R₀_lt hl m hη
  have hdep8 : dep ≤ η / 8 := depth_le_eighth d r₁ D.R₀ R l₂ m η
  have hdepl : dep ≤ l₂ * η / 4 := depth_le_lateral d r₁ D.R₀ R l₂ m η
  have hdepg : dep ≤ (R - D.R₀) / 4 := depth_le_gap d r₁ D.R₀ R l₂ m η
  -- Trivial case: the layer starts at or above `R₀` (also covers `σ > (R₀ + R)/2` and `rho > 0`)
  by_cases hleR₀ : D.R₀ ≤ σ - dep
  · exact glue_of_le D hleR₀ (Col σ) g hMz
  replace hleR₀ : σ - dep < D.R₀ := not_le.1 hleR₀
  -- Hence `r₀ ≤ σ ≤ (R₀ + R)/2`, so `σ` is in the margin class `m`
  obtain ⟨x, hxS, hxσ⟩ := hlo
  have hr₀σ : r₀ ≤ σ := hxS.1.1.trans hxσ
  have hσhi : σ ≤ (D.R₀ + R) / 2 := by linarith [D.R₀_lt]
  have hσ_mem : σ ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m :=
    hσ () ⟨⟨hr₀σ, hσhi⟩, trivial⟩
  have hσ_m2 : m 2 ≤ σ - r₁ := hσ_mem 2
  have hσ_m3 : m 3 ≤ R - σ := hσ_mem 3
  have hroom : r₁ + m 2 ≤ R - m 3 := by linarith
  obtain ⟨hrhi, hKG, hl₂, hmem⟩ := hK m hm hroom
  -- Unpack the 5 bounds inside `ηcap`
  have hηc : η ≤ min (CapFieldBdry3D.ηKorn (Kof m))
      (min ((1 + d) * r₁ / 2)
        (min (4 * d * (R - m 3) / (1 + d))
          (min (2 * m 2) ((R - D.R₀) / (2 * l₂))))) := by
    simpa [ηcap, hm, hroom] using hηcap
  have hηK : η ≤ CapFieldBdry3D.ηKorn (Kof m) := hηc.trans (min_le_left _ _)
  have hηr₁ : η ≤ (1 + d) * r₁ / 2 :=
    hηc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηsl : η ≤ 4 * d * (R - m 3) / (1 + d) :=
    hηc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηm2 : η ≤ 2 * m 2 :=
    hηc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hηgap : η ≤ (R - D.R₀) / (2 * l₂) :=
    hηc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hRm3_pos : 0 < R - m 3 := by have := hm 2; linarith
  have hsl_le : (1 + d) / (4 * d * (Kof m).rhi) * η ≤ 1 := by
    rw [hrhi]
    have hd1 : 0 < 1 + d := by linarith
    have hden : 0 < 4 * d * (R - m 3) := by positivity
    rw [div_mul_eq_mul_div, div_le_one hden]
    have := (le_div_iff₀ hd1).1 hηsl
    linarith
  have hgap_mul : l₂ * η ≤ (R - D.R₀) / 2 := by
    have h2l : 0 < 2 * l₂ := by positivity
    have := (le_div_iff₀ h2l).1 hηgap
    linarith
  -- Choose the cap radius `r` (`σ` if `σ ≤ R₀`, else `R₀`) and prove its unified properties
  have hrad : ∃ r : ℝ, r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m ∧
      r ≤ D.R₀ ∧ r ≤ σ ∧ σ - dep < r ∧ σ < r + l₂ * η / 4 ∧
      ((r = σ ∧ r + (Kof m).l₂ * η ≤ R) ∨ r = D.R₀) := by
    rcases le_or_gt σ D.R₀ with hσR₀ | hR₀σ
    · refine ⟨σ, hσ_mem, hσR₀, le_rfl, by linarith, by linarith [mul_pos hl hη],
        Or.inl ⟨rfl, ?_⟩⟩
      rw [hl₂]
      linarith [D.R₀_lt]
    · have hρ : rho d r₁ D.R₀ m ≤ 0 := by
        by_contra hpos
        have := le_sub_depth_of_rho_pos (R := R) (l₂ := l₂) hd (by linarith) (not_le.1 hpos)
          hσ_mem η
        exact (not_le.2 hleR₀) this
      have hR₀_mem : D.R₀ ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m :=
        mem_class_R₀_of_rho_nonpos hd hρ (by linarith)
      exact ⟨D.R₀, hR₀_mem, le_rfl, hR₀σ.le, hleR₀, by linarith, Or.inr rfl⟩
  obtain ⟨r, hr_mem, hrR₀, hrσ, hσdep_r, hσ_top, htop⟩ := hrad
  have hr_m2 : m 2 ≤ r - r₁ := hr_mem 2
  have hτ_r : τlo ≤ r - η / 2 := by linarith
  have hηr : η ≤ (1 + d) * r / 2 := by
    have : r₁ ≤ r := by linarith [hm 2]
    nlinarith
  set sl := (1 + d) / (4 * d * (Kof m).rhi)
  have hsl_pos : 0 < sl := by
    simp only [sl, hrhi]; positivity
  set γ₂ := 1 - sl * η / 4
  have hγ₂_pos : 0 < γ₂ := by simp only [γ₂]; linarith
  have hγ₂_lt : γ₂ < 1 := by simp only [γ₂]; linarith [mul_pos hsl_pos hη]
  -- Apply `glue_cone_layer` on `(r - η/4, r + l₂ η/4)` with target depth `a₀ = σ - dep`
  obtain ⟨v₂, hv₂_bdry, hv₂_pot, hv₂_zero⟩ :=
    glue_cone_layer hG D (a₂ := r - η / 4) (a₀ := σ - dep) (σ := σ) (b₂ := r + l₂ * η / 4)
      (γ₂ := γ₂) (by linarith) (by linarith) (by linarith) hσ_top
      (by linarith [D.R₀_lt]) hγ₂_pos hγ₂_lt hΩ fun u hu => by
      have hmO := hmem (rotTo u) r hr_mem
      have hs₀ := s₀_pos_of hmO.rr_pos hmO.d_pos hη hηr
      let c := mkCap hmO hKG hη hs₀
      have hc : c ∈ caps (Kof := Kof) G τlo D.R₀ R m η σ :=
        capOK_mkCap hmO hKG hη hηK hηr hsl_le hτ_r hrR₀ hrσ htop
      have hpiece : pieceOf c = coneP u γ₂ (r - η / 4) (r + l₂ * η / 4) := by
        dsimp only [pieceOf, c, mkCap, γ₂, sl]
        rw [rotTo_e0 hu, hl₂]
        rfl
      obtain ⟨w, hw1, hw2, hw3⟩ := hcap c hc
      rw [hpiece] at hw2 hw3
      exact ⟨w, hw1, hw2, hw3⟩
  refine ⟨v₂, hv₂_bdry, hv₂_pot, ?_⟩
  filter_upwards [hv₂_zero] with z hz hzC
  exact hz (hCol σ hzC)

end CapSplitGlue

end MathlibExt.Analysis.Scattering.CapCoverGlue3D
