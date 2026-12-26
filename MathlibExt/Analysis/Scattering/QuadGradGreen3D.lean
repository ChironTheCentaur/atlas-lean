/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Green identity on the cube (Lemma G)

Rung R2 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Lemma G). Green's second identity on
`Q = (0,π)³` for functions `C²` up to the boundary, from Mathlib's divergence theorem on boxes:
`∫_Q (Δu·w − u·Δw) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) (∂ᵢu·w − u·∂ᵢw)`.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### Regularity up to the boundary -/

lemma cubeQc_eq_Icc : cubeQc = Icc (0 : R3) (fun _ => π) := by
  rw [cubeQc, ← Set.pi_univ_Icc]; rfl

lemma uniqueDiffOn_cubeQc : UniqueDiffOn ℝ cubeQc := by
  refine uniqueDiffOn_convex (convex_pi fun _ _ => convex_Icc 0 π) ⟨fun _ => π / 2, ?_⟩
  refine interior_mono cubeQ_subset_cubeQc (isOpen_cubeQ.interior_eq.symm ▸ ?_)
  intro i _
  exact ⟨by positivity, by linarith [Real.pi_pos]⟩

lemma contDiffOn_pdW {n : ℕ} {u : R3 → ℝ} (hu : ContDiffOn ℝ (n + 1) u cubeQc) (i : Fin 3) :
    ContDiffOn ℝ n (pdW i u) cubeQc :=
  (hu.fderivWithin uniqueDiffOn_cubeQc le_rfl).clm_apply contDiffOn_const

lemma continuousOn_pdW {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (i : Fin 3) :
    ContinuousOn (pdW i u) cubeQc :=
  (contDiffOn_pdW (n := 1) hu i).continuousOn

lemma continuousOn_lapW {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) :
    ContinuousOn (lapW u) cubeQc := by
  unfold lapW
  exact continuousOn_finsetSum _ fun i _ =>
    (contDiffOn_pdW (n := 0) (contDiffOn_pdW (n := 1) hu i) i).continuousOn

lemma differentiableAt_pd {u : R3 → ℝ} {x : R3} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    DifferentiableAt ℝ (pd i u) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

lemma pdW_eventuallyEq (i : Fin 3) (u : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) :
    pdW i u =ᶠ[𝓝 x] pd i u :=
  Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun _ hy => pdW_eq_pd i u hy

/-! ### Green's second identity -/

/-- The flux `∂ᵢu·w − u·∂ᵢw` (one-sided derivatives on the faces). -/
def gFlux (u w : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := pdW i u x * w x - u x * pdW i w x

/-- The same flux with free derivatives (equal to `gFlux` inside `Q`). -/
def gFluxI (u w : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ := pd i u x * w x - u x * pd i w x

lemma fderiv_gFluxI_apply {u w : R3 → ℝ} {x : R3} (hu : ContDiffAt ℝ 2 u x)
    (hw : ContDiffAt ℝ 2 w x) (i : Fin 3) :
    fderiv ℝ (gFluxI u w i) x (Pi.single i 1) =
      pd i (pd i u) x * w x - u x * pd i (pd i w) x := by
  have hu1 := hu.differentiableAt (by norm_num)
  have hw1 := hw.differentiableAt (by norm_num)
  have hpu := differentiableAt_pd hu i
  have hpw := differentiableAt_pd hw i
  have e : gFluxI u w i = fun y => pd i u y * w y - u y * pd i w y := rfl
  have H : HasFDerivAt (fun y => pd i u y * w y - u y * pd i w y)
      ((pd i u x • fderiv ℝ w x + w x • fderiv ℝ (pd i u) x) -
        (u x • fderiv ℝ (pd i w) x + pd i w x • fderiv ℝ u x)) x :=
    (hpu.hasFDerivAt.mul hw1.hasFDerivAt).sub (hu1.hasFDerivAt.mul hpw.hasFDerivAt)
  rw [e, H.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change pd i u x * pd i w x + w x * pd i (pd i u) x -
      (u x * pd i (pd i w) x + pd i w x * pd i u x) = _
  ring

/-- **Green's second identity on the cube.** For `u, w ∈ C²(Q̄)`:
`∫_Q (Δu·w − u·Δw) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) (∂ᵢu·w − u·∂ᵢw)`. -/
theorem green_cube {u w : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (hw : ContDiffOn ℝ 2 w cubeQc) :
    ∫ x in cubeQ, (lapW u x * w x - u x * lapW w x) =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gFlux u w i (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gFlux u w i (Fin.insertNth i 0 y)) := by
  set h : R3 → ℝ := fun x => lapW u x * w x - u x * lapW w x
  set f' : Fin 3 → R3 → R3 →L[ℝ] ℝ := fun i x => fderiv ℝ (gFluxI u w i) x
  have hcQ : ∀ x ∈ cubeQ, ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 w x := fun x hx =>
    ⟨hu.contDiffAt (cubeQc_mem_nhds hx), hw.contDiffAt (cubeQc_mem_nhds hx)⟩
  have hdiv : ∀ x ∈ cubeQ, ∑ i, f' i x (Pi.single i 1) = h x := by
    intro x hx
    obtain ⟨hux, hwx⟩ := hcQ x hx
    simp only [f', fderiv_gFluxI_apply hux hwx, h, lapW_eq_lap _ hx, lap]
    rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have hpi : (Set.pi univ fun i => Ioo ((0 : R3) i) ((fun _ => π : R3) i)) = cubeQ := rfl
  have hcont : ContinuousOn h cubeQc :=
    ((continuousOn_lapW hu).mul hw.continuousOn).sub (hu.continuousOn.mul (continuousOn_lapW hw))
  have hhint : MeasureTheory.IntegrableOn h cubeQc :=
    hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hae : cubeQ =ᵐ[MeasureTheory.volume] Icc (0 : R3) (fun _ => π) := by
    rw [← hpi]; exact MeasureTheory.Measure.univ_pi_Ioo_ae_eq_Icc
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have Hi : MeasureTheory.IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1))
      (Icc (0 : R3) (fun _ => π)) := by
    rw [← MeasureTheory.integrableOn_congr_set_ae hae]
    exact ((hhint.mono_set cubeQ_subset_cubeQc).congr_fun (fun x hx => (hdiv x hx).symm) hmeas)
  have key := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (0 : R3)
    (fun _ => π) (fun _ => Real.pi_pos.le) (gFlux u w) f' ∅ Set.countable_empty
    (fun i => by
      rw [← cubeQc_eq_Icc]
      exact ((continuousOn_pdW hu i).mul hw.continuousOn).sub
        (hu.continuousOn.mul (continuousOn_pdW hw i)))
    (fun x hx i => by
      rw [Set.sdiff_empty, hpi] at hx
      obtain ⟨hux, hwx⟩ := hcQ x hx
      have hd : DifferentiableAt ℝ (gFluxI u w i) x :=
        ((differentiableAt_pd hux i).mul (hwx.differentiableAt (by norm_num))).sub
          ((hux.differentiableAt (by norm_num)).mul (differentiableAt_pd hwx i))
      refine hd.hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [pdW_eventuallyEq i u hx, pdW_eventuallyEq i w hx] with y h1 h2
      simp only [gFlux, gFluxI, h1, h2])
    Hi
  rw [MeasureTheory.setIntegral_congr_set hae.symm,
    MeasureTheory.setIntegral_congr_fun hmeas hdiv] at key
  rw [key]
  rfl


/-! ### Lemma G -/

lemma lapW_sub {f g : R3 → ℝ} (hf : ContDiffOn ℝ 2 f cubeQc) (hg : ContDiffOn ℝ 2 g cubeQc)
    {x : R3} (hx : x ∈ cubeQ) : lapW (fun y => f y - g y) x = lapW f x - lapW g x := by
  rw [lapW_eq_lap _ hx, lapW_eq_lap _ hx, lapW_eq_lap _ hx, lap, lap, lap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : pd i (fun y => f y - g y) =ᶠ[𝓝 x] fun y => pd i f y - pd i g y := by
    filter_upwards [isOpen_cubeQ.mem_nhds hx] with y hy
    have hfy := (hf.contDiffAt (cubeQc_mem_nhds hy)).differentiableAt (by norm_num)
    have hgy := (hg.contDiffAt (cubeQc_mem_nhds hy)).differentiableAt (by norm_num)
    simp only [pd]
    rw [fderiv_fun_sub hfy hgy]; rfl
  have hpf := differentiableAt_pd (hf.contDiffAt (cubeQc_mem_nhds hx)) i
  have hpg := differentiableAt_pd (hg.contDiffAt (cubeQc_mem_nhds hx)) i
  change fderiv ℝ (pd i (fun y => f y - g y)) x (Pi.single i 1) = _
  rw [hev.fderiv_eq, fderiv_fun_sub hpf hpg]; rfl

lemma insertNth_mem_cubeQc (i : Fin 3) {c : ℝ} (hc : c ∈ Icc 0 π) {y : Fin 2 → ℝ}
    (hy : y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π)) : Fin.insertNth i c y ∈ cubeQc := by
  intro j _
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simpa using hc
  · simp only [Fin.insertNth_apply_succAbove]
    exact ⟨hy.1 k, hy.2 k⟩

lemma insertNth_not_mem_cubeQ (i : Fin 3) {c : ℝ} (hc : c = 0 ∨ c = π) (y : Fin 2 → ℝ) :
    Fin.insertNth i c y ∉ cubeQ := fun h => by
  have := h i (mem_univ i)
  simp only [Fin.insertNth_apply_same, Set.mem_Ioo] at this
  rcases hc with rfl | rfl
  · exact lt_irrefl _ this.1
  · exact lt_irrefl _ this.2

/-- **Lemma G.** For two small solutions with the same data `v` and a harmonic `v₀ ∈ C²`:
`∫_Q (B_{P₁}(u₁) − B_{P₂}(u₂)) v₀ = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) ∂ᵢ(u₁ − u₂) · v₀`. -/
theorem lemmaG {P₁ P₂ : QGCoeff} {r₀ : ℝ} {v u₁ u₂ : R3 → ℝ} (h₁ : IsSmallSol P₁ r₀ v u₁)
    (h₂ : IsSmallSol P₂ r₀ v u₂) {v₀ : R3 → ℝ} (hv₀ : ContDiff ℝ 2 v₀)
    (hharm : ∀ x, lap v₀ x = 0) :
    ∫ x in cubeQ, (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          pdW i (fun x => u₁ x - u₂ x) (Fin.insertNth i π y) * v₀ (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          pdW i (fun x => u₁ x - u₂ x) (Fin.insertNth i 0 y) * v₀ (Fin.insertNth i 0 y)) := by
  have hd : ContDiffOn ℝ 2 (fun x => u₁ x - u₂ x) cubeQc := h₁.1.sub h₂.1
  have hG := green_cube hd hv₀.contDiffOn
  have hL : ∀ x ∈ cubeQ, (lapW (fun x => u₁ x - u₂ x) x * v₀ x - (u₁ x - u₂ x) * lapW v₀ x) =
      (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x := by
    intro x hx
    rw [lapW_sub h₁.1 h₂.1 hx, lapW_eq_lap v₀ hx, hharm]
    have e1 := h₁.2.1 x hx; have e2 := h₂.2.1 x hx
    have : lapW u₁ x - lapW u₂ x = bForm P₁ u₁ x - bForm P₂ u₂ x := by linarith
    rw [this]; ring
  rw [MeasureTheory.setIntegral_congr_fun isOpen_cubeQ.measurableSet hL] at hG
  rw [hG]
  have hface : ∀ i : Fin 3, ∀ c : ℝ, c = 0 ∨ c = π → ∀ y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π),
      gFlux (fun x => u₁ x - u₂ x) v₀ i (Fin.insertNth i c y) =
        pdW i (fun x => u₁ x - u₂ x) (Fin.insertNth i c y) * v₀ (Fin.insertNth i c y) := by
    intro i c hc y hy
    have hcI : c ∈ Icc 0 π := by
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, Real.pi_pos.le⟩
      · exact ⟨Real.pi_pos.le, le_rfl⟩
    have hb : Fin.insertNth i c y ∈ cubeQc \ cubeQ :=
      ⟨insertNth_mem_cubeQc i hcI hy, insertNth_not_mem_cubeQ i hc y⟩
    rw [gFlux, h₁.2.2.1 _ hb, h₂.2.2.1 _ hb, sub_self, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (hface i π (Or.inr rfl)),
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc (hface i 0 (Or.inl rfl))]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
