/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D
public import MathlibExt.Analysis.Scattering.GraphLimitUC3D
public import MathlibExt.Analysis.Scattering.CollarCutConnected3D

/-!
# Rung 5d: step 5 and the headline `LocalInjectivity`

This file closes rung 5d of the curved 3D tensor rigidity line (Stefanov–Uhlmann–Vasy's local
injectivity step, solenoidal-gauge coupling with a cutoff) from its named hypotheses.

* **The profile** `prof s = smoothTransition (1 − s)`: a `SlabProfile` that is `1` exactly on
  `s ≤ 0` and positive exactly on `s < 1`. With it, `collar ∩ {ψ > 0}` is the cut collar
  `CollarCutConnected3D.cutSet` at height `X₁ = η(1 + λ_t + λ_w)` and radius `2 Y_c`
  (`mem_cutSet_of_collar`, `psi_pos_of_mem_cutSet`), which is preconnected.
* **`PsiCutoffFacts K`** (named): for `ψ = c.psi ψ₀ ψ₁`, at small `η`, `Y_c > 0`, `ψ` is smooth,
  `ψ = 1` on `M ∩ region`, and `|V_j ψ| ≤ ε` on the region. These are the lemmas of thread "Prove
  lateral decay bound for tensor rigidity" (`LateralSectorCollar3D.Yc_pos`, `contDiff_psi`,
  `psi_eq_one ∘ mem_U_of_mem_M`, `psi_frame_le` + `psiBound_small`, branch
  `claude/project-thread-f4l0n7` @ bb63eace6); the discharge is a wrapper.
* **`step5_chart`**: on one chart, from the step-3 and step-4 data, the output of the headline:
  `P = ψ g₂ = 0` (step 3), so the collar mass vanishes, `v = 0` on the slab and the lateral zone,
  `p₀ = 0` on the cut collar, unique continuation (`graph_limit_uc`) gives `v = 0` on the cut
  collar,
  and `(v₂, p) = (ψ v, ψ p₀)` (approximants `ψ w n`) has `p = u` on the region and `v₂ = 0` on the
  collar.
* **`localInjectivity_le`, `local_injectivity`**: the headline, in the order `∃ F₀ ∀ F ≥ F₀ ∃ η₀`,
  from `NormalKernelCoV`, `ClosedRangePot`, `StarSolBound`, `NormalUpperBound`, `HZero`,
  `CTInstanceDsF`, `LateralSectorCollar` and `PsiCutoffFacts`. `localInjectivity_le` also caps
  `η₀ ≤ η_cap` for any `η_cap > 0` (the end theorem's class constant `η_ch` goes there).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm continuous_ynorm)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D
open MathlibExt.Analysis.Scattering.CollarCutConnected3D
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D

namespace MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D

/-! ## The profile -/

/-- The profile `prof s = smoothTransition (1 − s)`: `1` on `s ≤ 0`, `0` on `s ≥ 1`. -/
def prof (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

theorem slabProfile_prof : SlabProfile prof :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
    fun s hs => Real.smoothTransition.one_of_one_le (by linarith),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

theorem prof_pos {s : ℝ} (hs : s < 1) : 0 < prof s :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem prof_lt_one {s : ℝ} (hs : 0 < s) : prof s < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem lt_one_of_prof_pos {s : ℝ} (h : 0 < prof s) : s < 1 := by
  by_contra hs
  rw [slabProfile_prof.2.2.1 s (not_lt.1 hs)] at h
  exact lt_irrefl _ h

theorem pos_of_prof_lt_one {s : ℝ} (h : prof s < 1) : 0 < s := by
  by_contra hs
  rw [slabProfile_prof.2.1 s (not_lt.1 hs)] at h
  exact lt_irrefl _ h

/-! ## The named cutoff facts -/

/-- **PsiCutoffFacts K** (named; thread "Prove lateral decay bound for tensor rigidity" proves every
clause, `LateralSectorCollar3D` @ bb63eace6, at `η ≤ ηLat K`). For every pair of profiles and
every `ε > 0`, at small `η`: `Y_c > 0`, `ψ = c.psi ψ₀ ψ₁` is smooth, `ψ = 1` on `M ∩ region`, and
its frame derivatives are at most `ε` on the region. -/
def PsiCutoffFacts (K : ChartClass) : Prop :=
  ∀ ψ₀ ψ₁, SlabProfile ψ₀ → SlabProfile ψ₁ → ∀ ε : ℝ, 0 < ε → ∃ η₁ > 0, ∀ c : ChartAt K,
    c.η ≤ η₁ →
    0 < c.Yc ∧ ContDiff ℝ ∞ (c.psi ψ₀ ψ₁) ∧
      (∀ z ∈ c.ch.region, z ∈ c.M → c.psi ψ₀ ψ₁ z = 1) ∧
      ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ (c.psi ψ₀ ψ₁) z (c.ch.frame z j)| ≤ ε

/-! ## The chart geometry of `ψ = c.psi prof prof` -/

section Geometry

variable {K : ChartClass} (c : ChartAt K)

/-- The cut height `X₁ = η + λ_t η + λ_w η`. -/
def X₁ : ℝ := c.η + K.lt * c.η + K.lw * c.η

/-- The cut collar of the chart: `collar ∩ {‖Ψ‖ < levB} ∩ {x < X₁} ∩ {|y| < 2 Y_c}` (the level cut
`levB = r + (l₂ − λ_w/3) η` of `ψ_lev` in place of the lateral sphere). -/
def cutU : Set E3 := cutSet c.O c.rr c.d c.η ((K.l₂ - K.lw / 3) * c.η) (X₁ c) (2 * c.Yc)

lemma ch_x_eq : c.ch.x = xc c.rr c.d c.η := rfl

lemma mem_region_iff {z : E3} :
    z ∈ c.ch.region ↔ 0 < xc c.rr c.d c.η z ∧ ‖Ψ c.O c.rr c.d c.η z‖ < c.rr + K.l₂ * c.η :=
  Iff.rfl

lemma mem_M_iff {z : E3} : z ∈ c.M ↔ ‖Ψ c.O c.rr c.d c.η z‖ ≤ c.rr := Iff.rfl

lemma lwη_pos : 0 < K.lw * c.η := mul_pos K.lw_pos c.η_pos

lemma psiX_nonneg (z : E3) : 0 ≤ c.psiX prof z := (slabProfile_prof.2.2.2 _).1

lemma psiX_le_one (z : E3) : c.psiX prof z ≤ 1 := (slabProfile_prof.2.2.2 _).2

lemma psiLat_nonneg (z : E3) : 0 ≤ c.psiLat prof z := (slabProfile_prof.2.2.2 _).1

lemma psiLat_le_one (z : E3) : c.psiLat prof z ≤ 1 := (slabProfile_prof.2.2.2 _).2

lemma psiLev_nonneg (z : E3) : 0 ≤ c.psiLev prof z := (slabProfile_prof.2.2.2 _).1

lemma psiLev_le_one (z : E3) : c.psiLev prof z ≤ 1 := (slabProfile_prof.2.2.2 _).2

lemma psi_mem_Icc (z : E3) : c.psi prof prof z ∈ Icc (0 : ℝ) 1 := by
  have h2 : c.psiX prof z * c.psiLat prof z ≤ 1 :=
    (mul_le_mul ((psiX_le_one c) z) ((psiLat_le_one c) z) ((psiLat_nonneg c) z)
      zero_le_one).trans_eq (one_mul 1)
  exact ⟨mul_nonneg (mul_nonneg ((psiX_nonneg c) z) ((psiLat_nonneg c) z)) ((psiLev_nonneg c) z),
    (mul_le_mul h2 ((psiLev_le_one c) z) ((psiLev_nonneg c) z) zero_le_one).trans_eq (one_mul 1)⟩

/-- `ψX > 0` gives `x < X₁`. -/
lemma x_lt_of_psiX_pos {z : E3} (h : 0 < c.psiX prof z) : c.ch.x z < X₁ c := by
  have h1 := lt_one_of_prof_pos h
  rw [div_lt_one (lwη_pos c)] at h1
  unfold X₁; linarith

/-- `x < X₁` gives `ψX > 0`. -/
lemma psiX_pos_of_x_lt {z : E3} (h : c.ch.x z < X₁ c) : 0 < c.psiX prof z := by
  refine prof_pos ?_
  rw [div_lt_one (lwη_pos c)]
  unfold X₁ at h; linarith

/-- `ψX < 1` gives `x > η + λ_t η`. -/
lemma x_gt_of_psiX_lt {z : E3} (h : c.psiX prof z < 1) : c.η + K.lt * c.η < c.ch.x z := by
  have h1 := pos_of_prof_lt_one h
  rw [div_pos_iff_of_pos_right (lwη_pos c)] at h1
  linarith

/-- `x ≥ δ` with `X₁ ≤ δ` gives `ψ = 0`. -/
lemma psi_eq_zero_of_le {δ : ℝ} (hδ : X₁ c ≤ δ) {z : E3} (hz : δ ≤ c.ch.x z) :
    c.psi prof prof z = 0 := by
  have h0 : c.psiX prof z = 0 := by
    refine slabProfile_prof.2.2.1 _ ?_
    rw [le_div_iff₀ (lwη_pos c)]
    unfold X₁ at hδ; linarith
  simp [ChartAt.psi, h0]

lemma ynorm_lt_of_psiLat_pos (hY : 0 < c.Yc) {z : E3} (h : 0 < c.psiLat prof z) :
    ynorm z < 2 * c.Yc := by
  have h1 := lt_one_of_prof_pos h
  rw [div_lt_one hY] at h1
  linarith

lemma psiLat_pos_of_ynorm_lt (hY : 0 < c.Yc) {z : E3} (h : ynorm z < 2 * c.Yc) :
    0 < c.psiLat prof z := by
  refine prof_pos ?_
  rw [div_lt_one hY]
  linarith

/-- `ψ_lev > 0` gives `‖Ψ‖ < levB`. -/
lemma norm_Ψ_lt_of_psiLev_pos {z : E3} (h : 0 < c.psiLev prof z) :
    ‖Ψ c.O c.rr c.d c.η z‖ < c.levB := by
  have h1 := lt_one_of_prof_pos h
  rw [div_lt_one (levGap_pos c)] at h1
  have hB := (levA_pos c).trans (levA_lt_levB c)
  have : ‖Ψ c.O c.rr c.d c.η z‖ ^ 2 < c.levB ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hB.le this

/-- `‖Ψ‖ < levB` gives `ψ_lev > 0`. -/
lemma psiLev_pos_of_norm_Ψ_lt {z : E3} (h : ‖Ψ c.O c.rr c.d c.η z‖ < c.levB) :
    0 < c.psiLev prof z := by
  refine prof_pos ?_
  rw [div_lt_one (levGap_pos c)]
  have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  linarith

lemma psiLev_pos_of_psi_pos {z : E3} (h : 0 < c.psi prof prof z) : 0 < c.psiLev prof z := by
  rcases ((psiLev_nonneg c) z).lt_or_eq with h' | h'
  · exact h'
  · simp [ChartAt.psi, ← h'] at h

lemma psiX_pos_of_psi_pos {z : E3} (h : 0 < c.psi prof prof z) : 0 < c.psiX prof z := by
  rcases ((psiX_nonneg c) z).lt_or_eq with h' | h'
  · exact h'
  · simp [ChartAt.psi, ← h'] at h

lemma psiLat_pos_of_psi_pos {z : E3} (h : 0 < c.psi prof prof z) : 0 < c.psiLat prof z := by
  rcases ((psiLat_nonneg c) z).lt_or_eq with h' | h'
  · exact h'
  · simp [ChartAt.psi, ← h'] at h

/-- The cut collar lies in the collar. -/
lemma cutU_subset_collar : cutU c ⊆ c.collar := fun _ ⟨h0, hR, hr, _, _⟩ =>
  ⟨⟨h0, hR.trans_le (by have := mul_pos K.lw_pos c.η_pos; nlinarith)⟩,
    fun hM => absurd (lt_of_lt_of_le hr hM) (lt_irrefl _)⟩

lemma cutU_subset_region : cutU c ⊆ c.ch.region := fun _ hz => ((cutU_subset_collar c) hz).1

/-- `ψ > 0` on the cut collar. -/
lemma psi_pos_of_mem_cutU (hY : 0 < c.Yc) {z : E3} (hz : z ∈ cutU c) :
    0 < c.psi prof prof z :=
  mul_pos (mul_pos ((psiX_pos_of_x_lt c) hz.2.2.2.1) ((psiLat_pos_of_ynorm_lt c) hY hz.2.2.2.2))
    ((psiLev_pos_of_norm_Ψ_lt c) (by
      have h := hz.2.1
      unfold ChartAt.levB; linarith))

/-- `collar ∩ {ψ > 0}` lies in the cut collar. -/
lemma mem_cutU_of_collar (hY : 0 < c.Yc) {z : E3} (hz : z ∈ c.collar)
    (hψ : 0 < c.psi prof prof z) : z ∈ cutU c :=
  ⟨hz.1.1, by
      have := (norm_Ψ_lt_of_psiLev_pos c) ((psiLev_pos_of_psi_pos c) hψ)
      unfold ChartAt.levB at this; linarith,
    lt_of_not_ge hz.2, (x_lt_of_psiX_pos c) ((psiX_pos_of_psi_pos c) hψ),
    (ynorm_lt_of_psiLat_pos c) hY ((psiLat_pos_of_psi_pos c) hψ)⟩

lemma isOpen_cutU : IsOpen (cutU c) := isOpen_cutSet _ _ _

lemma isPreconnected_cutU (hηr : c.η < c.rr) : IsPreconnected (cutU c) := by
  have hr := c.mem.rr_pos
  have hd := c.mem.d_pos
  refine isPreconnected_cutSet c.s₀_pos hd.le hr ?_ ?_
  · have : c.d * c.rr ≤ c.rr := by nlinarith [c.mem.d_le_one]
    simp only [s₀]; nlinarith
  · unfold X₁; nlinarith [mul_pos K.lt_pos c.η_pos, mul_pos K.lw_pos c.η_pos]

/-- The slab part of the cut collar is nonempty. -/
lemma cutU_slab_nonempty (hY : 0 < c.Yc) :
    (cutU c ∩ {z | c.η + K.lt * c.η < c.ch.x z}).Nonempty := by
  have hr := c.mem.rr_pos
  have hd := c.mem.d_pos
  have hlt := mul_pos K.lt_pos c.η_pos
  have hlw := (lwη_pos c)
  have hroom : K.lt * c.η + K.lw * c.η / 2 < (K.l₂ - K.lw / 3) * c.η := by
    have := K.lateral_room
    have := K.lw_pos
    nlinarith [c.η_pos]
  obtain ⟨hmem, hx⟩ := axis_mem_cutSet (O := c.O) (η₂ := (K.l₂ - K.lw / 3) * c.η) (X := X₁ c)
    (Y := 2 * c.Yc)
    c.s₀_pos hr c.η_pos (by simp only [s₀]; ring)
    (X₀ := c.η + K.lt * c.η + K.lw * c.η / 2) (by linarith) (by unfold X₁; linarith)
    (by linarith) (by linarith)
  refine ⟨_, hmem, ?_⟩
  change c.η + K.lt * c.η < xc c.rr c.d c.η _
  rw [hx]; linarith

end Geometry

/-! ## Step 5 on one chart -/

section Step5

variable {K : ChartClass} (c : ChartAt K)

lemma ofReal_max_zero (C : ℝ) : ENNReal.ofReal (max C 0) = ENNReal.ofReal C := by
  rcases le_total C 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma conjDown_eq_zero {F : ℝ} {f : E3 → Sym6} (hf : ∀ z, z ∉ c.M ∩ c.ch.region → f z = 0)
    {z : E3} (hz : z ∉ c.M ∩ c.ch.region) : conjDown c.ch F f z = 0 := by
  simp [conjDown, hf z hz]

/-- `dsF (ψ w) = ψ dsF w + sym(dψ ⊗ w)` on the region. -/
lemma dsF_smul_eq (F : ℝ) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {w : E3 → Vec3C}
    (hw : ContDiff ℝ 1 w) {z : E3} (hz : z ∈ c.ch.region) :
    c.ch.dsF F (fun y => ((ψ y : ℝ) : ℂ) • w y) z =
      ((ψ z : ℝ) : ℂ) • c.ch.dsF F w z + commT c.ch ψ w z :=
  PotentialsCutoff3D.dsF_smul c.ch F hz (hψ.differentiable (by simp) z)
    (hw.differentiable one_ne_zero z)

/-- **Step 5 on one chart.** From the data of steps 1-4 on one chart (the graph-norm limit
`(w, v)` of `ClosedRangePot` for `u = [e^{-F/x} f]`, `N g₂ = 0`, `N` killing potentials,
`(★sol′)`, the upper bound, H-zero, the cutoff facts at frame bound `A`, the step-4 collar bound
`C′`, and the smallness `C (C_U + √Λ/F) (3A) √C′ < 1`), the headline's conclusion holds on the
chart. -/
theorem step5_chart (F : ℝ) (hF : 0 < F) (D : BoxData c F)
    (N : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r) {C δ₀ CU Λ : ℝ} (hC : 0 ≤ C) (hCU : 0 ≤ CU)
    (hstar : StarSolBoundOn D.B (fun u => ‖u‖) N D.div (admSet c c.Ulat) C δ₀)
    (hNU : NormalUpperBoundOn D.B (fun u => ‖u‖) N CU)
    (hHZ : ∀ h, D.B.hm1Box (D.one h) ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal ‖h‖)
    (hkill : ∀ q ∈ c.ch.potSpace F K.r, N q = 0)
    (hY : 0 < c.Yc) (hψ : ContDiff ℝ ∞ (c.psi prof prof))
    (hψM : ∀ z ∈ c.ch.region, z ∈ c.M → c.psi prof prof z = 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ c.ch.region, ∀ j, |fderiv ℝ (c.psi prof prof) z (c.ch.frame z j)| ≤ A)
    (hδ : X₁ c ≤ δ₀) (hηr : c.η < c.rr) {C' : ℝ} (hC' : 0 ≤ C')
    (h4 : ∀ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6), GraphLimitOffM c F w v₂ p →
      massOn c c.slab v₂ p + massOn c (c.cutZone prof prof) v₂ p ≤
        ENNReal.ofReal C' * cutMass c prof prof p)
    (hsmall : C * (CU + Real.sqrt Λ / F) * (3 * A) * Real.sqrt C' < 1)
    (f : E3 → Sym6) (hf : ∀ z, z ∉ c.M ∩ c.ch.region → f z = 0)
    (hmem : MemLp (conjDown c.ch F f) 2 (c.ch.measureF K.r))
    (hNg : N (c.ch.solProj F K.r (hmem.toLp _)) = 0)
    {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C} (hw : ∀ n, c.ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (c.ch.measureF K.r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) -
      ((hmem.toLp _ - c.ch.solProj F K.r (hmem.toLp _) : c.ch.L2F K.r) : E3 → Sym6)) 2
        (c.ch.measureF K.r)) atTop (𝓝 0)) :
    ∃ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6),
      (∀ n, c.ch.IsTestField (w n)) ∧
      AEStronglyMeasurable v₂ volume ∧ AEStronglyMeasurable p volume ∧
      Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
      (∀ᵐ z ∂(c.ch.measureF K.r).restrict c.ch.region, p z = conjDown c.ch F f z) ∧
      (∀ᵐ z ∂volume.restrict c.collar, v₂ z = 0) := by
  set μ := c.ch.measureF K.r with hμ
  set u : c.ch.L2F K.r := hmem.toLp _ with hudef
  set g := c.ch.solProj F K.r u with hg
  set ψ := c.psi prof prof with hψdef
  set p₀ : E3 → Sym6 := ((u - g : c.ch.L2F K.r) : E3 → Sym6) with hp₀
  have hreg := PotentialsCutoff3D.ae_mem_region c.ch K.r
  have hu : (u : E3 → Sym6) =ᵐ[μ] conjDown c.ch F f := hmem.coeFn_toLp
  have hsub := Lp.coeFn_sub u g
  have h01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1 := (psi_mem_Icc c)
  have hψc : Continuous fun z => ((ψ z : ℝ) : ℂ) := Complex.continuous_ofReal.comp hψ.continuous
  -- `u = 0` off `M`, hence where `ψ ≠ 1`
  have hu1 : ∀ᵐ z ∂μ, ψ z ≠ 1 → (u : E3 → Sym6) z = 0 := by
    filter_upwards [hu] with z hz hne
    rw [hz]
    exact (conjDown_eq_zero c) hf fun ⟨hM, hR⟩ => hne (hψM z hR hM)
  have hu0 : ∀ᵐ z ∂μ, z ∉ c.M → (u : E3 → Sym6) z = 0 := by
    filter_upwards [hu] with z hz hM
    rw [hz]
    exact (conjDown_eq_zero c) hf fun h => hM h.1
  have hψδ : ∀ z, δ₀ ≤ c.ch.x z → ψ z = 0 := fun z hz => (psi_eq_zero_of_le c) hδ hz
  -- the set `S ⊇ supp dψ`
  set S := c.slab ∪ c.cutZone prof prof with hSdef
  have hxc : Continuous c.ch.x := (contDiff_xc (n := 0)).continuous
  have hslabm : MeasurableSet c.slab :=
    c.ch.isOpen_region.measurableSet.inter
      ((measurableSet_le measurable_const hxc.measurable).inter
        (measurableSet_le hxc.measurable measurable_const))
  have hcutm : MeasurableSet (c.cutZone prof prof) :=
    (isOpen_cutZone c slabProfile_prof slabProfile_prof).measurableSet
  have hSm : MeasurableSet S := hslabm.union hcutm
  have hS : ∀ z ∈ c.ch.region, fderiv ℝ ψ z ≠ 0 → z ∈ S := by
    intro z hz hd
    have hψ1 : ψ z ≠ 1 := fun h => hd (fderiv_eq_zero_of_eq_one h01 h)
    have hψ0 : ψ z ≠ 0 := fun h => hd (fderiv_eq_zero_of_eq_zero h01 h)
    have hpos : 0 < ψ z := lt_of_le_of_ne (h01 z).1 (Ne.symm hψ0)
    have hX0 := (psiX_pos_of_psi_pos c) hpos
    by_cases hX1 : c.psiX prof z < 1
    · left
      exact ⟨hz, ((x_gt_of_psiX_lt c) hX1).le, ((x_lt_of_psiX_pos c) hX0).le⟩
    · right
      have hX : c.psiX prof z = 1 := le_antisymm ((psiX_le_one c) z) (not_lt.1 hX1)
      have hL1 : c.psiLat prof z * c.psiLev prof z < 1 := by
        refine lt_of_le_of_ne ((mul_le_mul ((psiLat_le_one c) z) ((psiLev_le_one c) z)
          ((psiLev_nonneg c) z) zero_le_one).trans_eq (one_mul 1)) fun h => hψ1 ?_
        simp [hψdef, ChartAt.psi, hX, h]
      exact ⟨⟨⟨hz, fun hM => hψ1 (hψM z hz hM)⟩, hX0⟩, hL1⟩
  -- the graph limit is solenoidal off `M`
  have hsolM : ∀ φ, c.ch.IsTestField φ → Disjoint (tsupport φ) c.M →
      ∫ z, ⟪p₀ z, c.ch.dsF F φ z⟫_ℂ ∂μ = 0 := by
    intro φ hφ hdis
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
    have hm := PotentialsDensity3D.memLp_dsF c.ch F K.r hφ1 hφ.2.1 hφ.2.2
    have key : ∀ h : c.ch.L2F K.r, ∫ z, ⟪(h : E3 → Sym6) z, c.ch.dsF F φ z⟫_ℂ ∂μ =
        ⟪h, hm.toLp _⟫_ℂ := by
      intro h
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with z hz
      rw [hz]
    have hg0 := divF_solProj_eq_zero c F u φ hφ
    simp only [divF, hφ, ite_true] at hg0
    have hu0' : ∫ z, ⟪(u : E3 → Sym6) z, c.ch.dsF F φ z⟫_ℂ ∂μ = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hu0] with z hz
      by_cases hzM : z ∈ c.M
      · have hzt : z ∉ tsupport φ := fun h => Set.disjoint_left.1 hdis h hzM
        simp [c.ch.dsF_eq_zero_of_notMem F hzt]
      · simp [hz hzM]
    rw [hp₀, key, inner_sub_left, ← key, ← key, hu0', hg, hg0, sub_zero]
  have hGL : GraphLimitOffM c F w v p₀ := ⟨hw, hv, hp, hsolM⟩
  -- step 4 on this graph limit
  have hZ := h4 w v p₀ hGL
  have hcolm : MeasurableSet c.collar := c.isOpen_collar.measurableSet
  have hcut : cutMass c prof prof p₀ ≤
      ∫⁻ z, ‖((ψ z : ℝ) : ℂ) • (g : E3 → Sym6) z‖ₑ ^ 2 ∂μ := by
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral c.collar _)
    refine setLIntegral_congr_fun_ae hcolm ?_
    filter_upwards [hu0, hsub] with z h1 h2 hzc
    rw [hp₀, h2, Pi.sub_apply, h1 hzc.2, zero_sub, smul_neg, eNorm_neg]
  have h4' : ∫⁻ z in S, (‖v z‖ₑ ^ 2 + ‖p₀ z‖ₑ ^ 2) ∂μ ≤
      ENNReal.ofReal C' * ∫⁻ z, ‖((ψ z : ℝ) : ℂ) • (g : E3 → Sym6) z‖ₑ ^ 2 ∂μ :=
    (lintegral_union_le _ _ _).trans (hZ.trans (by gcongr))
  -- step 3: `ψ g₂ = 0`
  have hψU : ∀ z ∈ c.ch.region, z ∉ c.Ulat → ψ z = 0 := fun z hz hU =>
    psi_eq_zero_of_not_Ulat c slabProfile_prof hz hU
  have hPg := step3_P_zero c F hF D N hC hCU hstar hNU hHZ hkill hψ h01 hψδ hψU hA0 hA u hNg hu1
    hw hv hp hSm hS hC' h4' hsmall
  -- the collar mass vanishes, so `v = 0` on `S`
  have hP0 : ∫⁻ z, ‖((ψ z : ℝ) : ℂ) • (g : E3 → Sym6) z‖ₑ ^ 2 ∂μ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hPg] with z hz
    rw [hg, hz]
    simp
  have hvL : MemLp v 2 μ := GraphLimitLocalZero3D.memLp_of_tendsto c.ch
    (fun n => GraphLimitLocalZero3D.memLp_testField c.ch K.r (hw n)) hv
  have hMS : ∫⁻ z in S, (‖v z‖ₑ ^ 2 + ‖p₀ z‖ₑ ^ 2) ∂μ = 0 := by
    have := h4'
    rw [hP0, mul_zero] at this
    exact le_antisymm this bot_le
  have hvS : ∀ᵐ z ∂μ, z ∈ S → v z = 0 := by
    have hae : AEMeasurable (fun z => ‖v z‖ₑ ^ 2 + ‖p₀ z‖ₑ ^ 2) (μ.restrict S) :=
      ((hvL.aestronglyMeasurable.eNorm.pow_const 2).add
        ((Lp.aestronglyMeasurable (u - g)).eNorm.pow_const 2)).restrict
    have h0 := (lintegral_eq_zero_iff' hae).1 hMS
    rw [Filter.EventuallyEq, ae_restrict_iff' hSm] at h0
    filter_upwards [h0] with z hz hzS
    have := hz hzS
    simp only [Pi.zero_apply, add_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at this
    exact this.1
  -- strongly measurable representatives
  set v' := hvL.aestronglyMeasurable.mk v with hv'def
  have hvv' : v =ᵐ[μ] v' := hvL.aestronglyMeasurable.ae_eq_mk
  have hv'm : StronglyMeasurable v' := hvL.aestronglyMeasurable.stronglyMeasurable_mk
  set p₀' := (Lp.aestronglyMeasurable (u - g)).mk p₀ with hp₀'def
  have hpp' : p₀ =ᵐ[μ] p₀' := (Lp.aestronglyMeasurable (u - g)).ae_eq_mk
  have hp₀'m : StronglyMeasurable p₀' := (Lp.aestronglyMeasurable (u - g)).stronglyMeasurable_mk
  have htv' : Tendsto (fun n => eLpNorm (w n - v') 2 μ) atTop (𝓝 0) := by
    refine hv.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hvv'] with z hz
    simp [hz]
  have htp' : Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p₀') 2 μ) atTop (𝓝 0) := by
    refine hp.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hpp'] with z hz
    simp only [Pi.sub_apply]
    rw [hz]
  -- unique continuation on the cut collar
  have hηr' := hηr
  have hUm : MeasurableSet (cutU c) := (isOpen_cutU c).measurableSet
  have hac : ∀ {W : Set E3} {A' : Set E3}, MeasurableSet W → W ⊆ A' → W ⊆ c.ch.region →
      volume.restrict W ≪ μ.restrict A' := fun hWm hWA hWr =>
    CollarAssembly3D.volume_restrict_ac (ch := c.ch) (r := K.r) hWm hWA hWr
  have hp0U : ∀ᵐ y ∂volume.restrict (cutU c), p₀' y = 0 := by
    have hμ : ∀ᵐ z ∂μ.restrict univ, z ∈ cutU c → p₀' z = 0 := by
      rw [Measure.restrict_univ]
      filter_upwards [hpp', hPg, hu0, hsub] with z h1 h2 h3 h4z hzU
      rw [← h1, hp₀, h4z, Pi.sub_apply, h3 ((cutU_subset_collar c) hzU).2, zero_sub, neg_eq_zero]
      have hψpos := (psi_pos_of_mem_cutU c) hY hzU
      have hne : ((ψ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hψpos.ne'
      exact (smul_eq_zero.1 h2).resolve_left hne
    have := (hac hUm (subset_univ _) (cutU_subset_region c)).ae_le hμ
    filter_upwards [this, ae_restrict_mem hUm] with z hz hzU
    exact hz hzU
  set W := cutU c ∩ {z | c.η + K.lt * c.η < c.ch.x z} with hWdef
  have hWo : IsOpen W := (isOpen_cutU c).inter (isOpen_lt continuous_const hxc)
  have hWS : W ⊆ S := fun z ⟨hzU, hzx⟩ =>
    Or.inl ⟨(cutU_subset_region c) hzU, hzx.le, hzU.2.2.2.1.le⟩
  have hv0W : ∀ᵐ y ∂volume.restrict W, v' y = 0 := by
    have hμ : ∀ᵐ z ∂μ.restrict S, v' z = 0 := by
      rw [ae_restrict_iff' hSm]
      filter_upwards [hvS, hvv'] with z h1 h2 hzS
      rw [← h2]; exact h1 hzS
    exact (hac hWo.measurableSet hWS (fun z hz => (cutU_subset_region c) hz.1)).ae_le hμ
  have hvU : ∀ᵐ y ∂volume.restrict (cutU c), v' y = 0 :=
    GraphLimitUC3D.graph_limit_uc (O := c.O) (rr := c.rr) (d := c.d) (η := c.η)
      (η₂ := K.l₂ * c.η) (Gm := c.G) (hs := c.s₀_pos) (hGm := c.mem.metric) F K.r
      (isOpen_cutU c) (cutU_subset_region c) ((isPreconnected_cutU c) hηr) hWo inter_subset_left
      ((cutU_slab_nonempty c) hY) hw hv'm.aestronglyMeasurable hp₀'m.aestronglyMeasurable hp0U hv0W
      htv' htp'
  -- the commutator term vanishes: `v = 0` where `dψ ≠ 0`
  have hcomm0 : ∀ᵐ z ∂μ, commT c.ch ψ v' z = 0 := by
    filter_upwards [hreg, hvS, hvv'] with z hz h1 h2
    have hle : ‖commT c.ch ψ v' z‖ ≤ 3 * A * ‖v' z‖ := norm_commT_le c.ch (hA z hz)
    by_cases hd : fderiv ℝ ψ z = 0
    · have h0 : ∀ i, |fderiv ℝ ψ z (c.ch.frame z i)| ≤ 0 := fun i => by simp [hd]
      have := norm_commT_le c.ch (v := v') h0
      exact norm_le_zero_iff.1 (by simpa using this)
    · have : v' z = 0 := by rw [← h2]; exact h1 (hS z hz hd)
      rw [this, norm_zero, mul_zero] at hle
      exact norm_le_zero_iff.1 hle
  -- the output
  refine ⟨fun n y => ((ψ y : ℝ) : ℂ) • w n y, fun y => ((ψ y : ℝ) : ℂ) • v' y,
    fun y => ((ψ y : ℝ) : ℂ) • p₀' y, fun n => isTestField_smul c.ch hψ (hw n),
    hψc.aestronglyMeasurable.smul hv'm.aestronglyMeasurable,
    hψc.aestronglyMeasurable.smul hp₀'m.aestronglyMeasurable, ?_, ?_, ?_, ?_⟩
  · -- `ψ w n → ψ v'`
    have hle : ∀ n, eLpNorm ((fun y => ((ψ y : ℝ) : ℂ) • w n y) - fun y => ((ψ y : ℝ) : ℂ) • v' y)
        2 μ ≤ eLpNorm (w n - v') 2 μ := fun n => by
      refine eLpNorm_mono (by
        exact (hψc.aestronglyMeasurable.smul
          (GraphLimitLocalZero3D.memLp_testField c.ch K.r (hw n)).aestronglyMeasurable).sub
          (hψc.aestronglyMeasurable.smul hv'm.aestronglyMeasurable)) fun z => ?_
      simp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 z).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv' (fun n => zero_le)
      hle
  · -- `dsF (ψ w n) → ψ p₀'`
    have hcommL : ∀ᵐ z ∂μ, ∀ n, ‖commT c.ch ψ (w n) z‖ ≤ 3 * A * ‖(w n - v') z‖ := by
      filter_upwards [hreg, hcomm0] with z hz h0 n
      have := norm_commT_le c.ch (v := w n - v') (hA z hz)
      rwa [← commT_sub, h0, sub_zero] at this
    have hbound : ∀ n, eLpNorm (c.ch.dsF F (fun y => ((ψ y : ℝ) : ℂ) • w n y) -
        fun y => ((ψ y : ℝ) : ℂ) • p₀' y) 2 μ ≤
        eLpNorm (c.ch.dsF F (w n) - p₀') 2 μ + ENNReal.ofReal (3 * A) * eLpNorm (w n - v') 2 μ := by
      intro n
      have hDL : MemLp (c.ch.dsF F (w n)) 2 μ :=
        PotentialsDensity3D.memLp_dsF c.ch F K.r ((hw n).1.of_le (by exact_mod_cast le_top))
          (hw n).2.1 (hw n).2.2
      have hwL : MemLp (w n) 2 μ := GraphLimitLocalZero3D.memLp_testField c.ch K.r (hw n)
      have hDp : AEStronglyMeasurable (c.ch.dsF F (w n) - p₀') μ :=
        hDL.aestronglyMeasurable.sub hp₀'m.aestronglyMeasurable
      have hwv : AEStronglyMeasurable (w n - v') μ :=
        hwL.aestronglyMeasurable.sub hv'm.aestronglyMeasurable
      have heq : (c.ch.dsF F (fun y => ((ψ y : ℝ) : ℂ) • w n y) -
          fun y => ((ψ y : ℝ) : ℂ) • p₀' y) =ᵐ[μ]
          (fun z => ((ψ z : ℝ) : ℂ) • (c.ch.dsF F (w n) - p₀') z) + commT c.ch ψ (w n) := by
        filter_upwards [hreg] with z hz
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [(dsF_smul_eq c) F hψ ((hw n).1.of_le (by exact_mod_cast le_top)) hz, smul_sub]
        abel
      rw [eLpNorm_congr_ae heq]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
      · refine eLpNorm_mono (by exact hψc.aestronglyMeasurable.smul hDp) fun z => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h01 z).2
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (aesm_commT c.ch hψ hwL.aestronglyMeasurable) ?_ _
        filter_upwards [hcommL] with z hz
        exact hz n
    have hlim : Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p₀') 2 μ +
        ENNReal.ofReal (3 * A) * eLpNorm (w n - v') 2 μ) atTop (𝓝 0) := by
      have := htp'.add
        (ENNReal.Tendsto.const_mul htv' (Or.inr (ENNReal.ofReal_ne_top (r := 3 * A))))
      rwa [mul_zero, add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      hbound
  · -- `ψ p₀' = u = e^{-F/x} f` on the region
    refine ae_restrict_of_ae ?_
    filter_upwards [hpp', hPg, hsub, hu1, hu] with z h1 h2 h3 h4z h5
    rw [← h1, hp₀, h3, Pi.sub_apply, smul_sub, h2, sub_zero, ← h5]
    by_cases hz : ψ z = 1
    · rw [hz, Complex.ofReal_one, one_smul]
    · rw [h4z hz, smul_zero]
  · -- `ψ v' = 0` on the collar
    have hvU' := (ae_restrict_iff' hUm).1 hvU
    rw [ae_restrict_iff' hcolm]
    filter_upwards [hvU'] with z hz hzc
    rcases (h01 z).1.lt_or_eq with hpos | h0
    · rw [hz ((mem_cutU_of_collar c) hY hzc hpos), smul_zero]
    · rw [← h0, Complex.ofReal_zero, zero_smul]

end Step5

/-! ## The headline -/

section Headline

variable {K : ChartClass} {Nt : NormalOps K} {Bx : BoxSystem K}

/-- **Local injectivity on one cap, with a cap on `η₀`.** From the named hypotheses of rung 5d, for
every `η_cap > 0`: `∃ F₀, ∀ F ≥ F₀, ∃ η₀ ∈ (0, η_cap]` with the conclusion of `LocalInjectivity`
on every chart of height `η ≤ η₀`. -/
theorem localInjectivity_le (hCoV : NormalKernelCoV K Nt) (hCRP : ClosedRangePot K)
    (hStar : StarSolBound K Bx Nt) (hNUB : NormalUpperBound K Bx Nt) (hHZ : HZero K Bx)
    (hCT : CTInstanceDsF K) (hLat : LateralSectorCollar K) (hPsi : PsiCutoffFacts K)
    {ηcap : ℝ} (hηcap : 0 < ηcap) :
    ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ ηcap ∧ ∀ c : ChartAt K, c.η ≤ η₀ →
    ∀ fam : CurveFamily c.ch, TrueFam K fam →
    ∀ f : E3 → Sym6, AEStronglyMeasurable f volume →
      (∀ z, z ∉ c.M ∩ c.ch.region → f z = 0) →
      ∀ hmem : MemLp (conjDown c.ch F f) 2 (c.ch.measureF K.r),
      Nt c F fam (hmem.toLp _) = 0 →
      ∃ (w : ℕ → E3 → Vec3C) (v₂ : E3 → Vec3C) (p : E3 → Sym6),
        (∀ n, c.ch.IsTestField (w n)) ∧
        AEStronglyMeasurable v₂ volume ∧ AEStronglyMeasurable p volume ∧
        Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) atTop (𝓝 0) ∧
        (∀ᵐ z ∂(c.ch.measureF K.r).restrict c.ch.region, p z = conjDown c.ch F f z) ∧
        (∀ᵐ z ∂volume.restrict c.collar, v₂ z = 0) := by
  obtain ⟨Fk, hkillP⟩ := normalKillsPot_of_kernelCoV hCoV
  obtain ⟨Fcov, hCoV⟩ := hCoV
  obtain ⟨Fcr, hCRP⟩ := hCRP
  obtain ⟨Fst, hStar⟩ := hStar
  obtain ⟨Fnu, hNUB⟩ := hNUB
  obtain ⟨Fhz, hHZ⟩ := hHZ
  obtain ⟨F4, h4⟩ := step4_collar_bound hCT hLat
  refine ⟨max (max (max Fcr Fst) (max Fnu Fhz)) (max (max F4 1) (max Fk Fcov)), fun F hF => ?_⟩
  have hFcr : Fcr ≤ F := le_trans (by simp) hF
  have hFst : Fst ≤ F := le_trans (by simp) hF
  have hFnu : Fnu ≤ F := le_trans (by simp) hF
  have hFhz : Fhz ≤ F := le_trans (by simp) hF
  have hF4 : F4 ≤ F := le_trans (by simp) hF
  have hF1 : 1 ≤ F := le_trans (by simp) hF
  have hFk : Fk ≤ F := le_trans (by simp) hF
  have hFcov : Fcov ≤ F := le_trans (by simp) hF
  obtain ⟨ηk, hηk, hkillP⟩ := hkillP F hFk
  obtain ⟨ηcov, hcov0, hCoV⟩ := hCoV F hFcov
  have hF0 : 0 < F := by linarith
  obtain ⟨ηcr, hηcr, CQ, hCQ⟩ := hCRP F hFcr
  obtain ⟨ηst, hηst, C, δ₀, hδ₀, hC⟩ := hStar F hFst
  obtain ⟨ηnu, hηnu, CU, hCU⟩ := hNUB F hFnu
  obtain ⟨ηhz, hηhz, Λ, hHZ⟩ := hHZ F hFhz
  obtain ⟨C', hC'0, η4, hη4, h4F⟩ := h4 F hF4 prof prof slabProfile_prof slabProfile_prof
  set Cp := max C 0
  set CUp := max CU 0
  set κ := Cp * (CUp + Real.sqrt Λ / F) * 3 * Real.sqrt C' with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set ε := 1 / (κ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : Cp * (CUp + Real.sqrt Λ / F) * (3 * ε) * Real.sqrt C' < 1 := by
    have : Cp * (CUp + Real.sqrt Λ / F) * (3 * ε) * Real.sqrt C' = κ / (κ + 1) := by
      rw [hκ, hε]; ring
    rw [this, div_lt_one (by positivity)]; linarith
  obtain ⟨ηψ, hηψ, hPsiF⟩ := hPsi prof prof slabProfile_prof slabProfile_prof ε hε0
  have hl : 0 < 1 + K.lt + K.lw := by linarith [K.lt_pos, K.lw_pos]
  have hrlo := K.rlo_pos
  set η₀ := min (min (min (min ηcr ηst) (min ηnu ηhz)) (min (min ηk ηcov) (min η4 ηψ)))
    (min (δ₀ / (1 + K.lt + K.lw)) (min (K.rlo / 2) ηcap)) with hη₀
  have hη₀pos : 0 < η₀ := by
    simp only [hη₀, lt_min_iff]
    refine ⟨⟨⟨⟨hηcr, hηst⟩, hηnu, hηhz⟩, ⟨hηk, hcov0⟩, hη4, hηψ⟩, div_pos hδ₀ hl, by linarith,
      hηcap⟩
  refine ⟨η₀, hη₀pos, by simp [hη₀], fun c hc fam hfam f _ hf hmem hN => ?_⟩
  simp only [hη₀, le_min_iff] at hc
  obtain ⟨⟨⟨⟨hccr, hcst⟩, hcnu, hchz⟩, ⟨hck, hccov⟩, hc4, hcψ⟩, hcδ, hcr, -⟩ := hc
  obtain ⟨hY, hψ, hψM, hA⟩ := hPsiF c hcψ
  have hNg := step1_sol_killed_N (hCoV c hccov) fam hfam (hmem.toLp _) hN
  obtain ⟨w, v, hw, hv, hp, -⟩ := hCQ c hccr (hmem.toLp _)
  have hstar : StarSolBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) (Bx c F).div
      (admSet c c.Ulat) Cp δ₀ := by
    intro u hu
    rw [ofReal_max_zero]
    exact hC c hcst fam hfam u hu
  have hNU : NormalUpperBoundOn (Bx c F).B (fun u => ‖u‖) (Nt c F fam) CUp := by
    intro u
    rw [ofReal_max_zero]
    exact hCU c hcnu fam hfam u
  have hδ : X₁ c ≤ δ₀ := by
    rw [le_div_iff₀ hl] at hcδ
    unfold X₁; nlinarith
  have hηr : c.η < c.rr := by
    have := c.mem.rr_mem.1
    linarith
  exact step5_chart c F hF0 (Bx c F) (Nt c F fam) (le_max_right C 0) (le_max_right CU 0) hstar hNU
    (hHZ c hchz) (hkillP c hck fam hfam) hY hψ hψM hε0.le hA hδ hηr hC'0 (h4F c hc4)
    hsmall f hf hmem hNg hw hv hp

/-- **Local injectivity on one cap (rung 5d), from its named hypotheses.** -/
theorem local_injectivity (hCoV : NormalKernelCoV K Nt) (hCRP : ClosedRangePot K)
    (hStar : StarSolBound K Bx Nt) (hNUB : NormalUpperBound K Bx Nt) (hHZ : HZero K Bx)
    (hCT : CTInstanceDsF K) (hLat : LateralSectorCollar K) (hPsi : PsiCutoffFacts K) :
    LocalInjectivity K Nt := by
  obtain ⟨F₀, h⟩ := localInjectivity_le hCoV hCRP hStar hNUB hHZ hCT hLat hPsi one_pos
  exact ⟨F₀, fun F hF => by
    obtain ⟨η₀, hη₀, -, hη⟩ := h F hF
    exact ⟨η₀, hη₀, hη⟩⟩

end Headline

end MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D
