/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
public import MathlibExt.Analysis.Scattering.SUVLaunchPullback3D

/-!
# True vs frozen launch direction on W3b's sheets (W5b-4)

On W3b's kernel sheets the weight is `w(z, q)`, a function of the LAUNCH data `q` from the own
point `z` (W2/W3 indexing; J0 answered by W3's owner 2026-12-31). The true sheet launches with the
true inverse launch map `ψ(z, y)`, the frozen sheet with the own-bend frozen model `frozenPsi`.
So the distance input of `curve_bridge_pts` is the distance between the two LAUNCH directions at
`z`, and `BoxModelOwnBend3D` (`box_model_le`, `box_model_fderiv_le`) already compares the two
launch vectors in box units. What is left is the normalization by the speed, which is where a
`1/‖Δ‖` appears; it is cancelled by the `O(t ‖Δ‖²)` launch-vector bound.

* `comp_dev_le`: for `N` with `‖DN‖ ≤ A`, `‖D²N‖ ≤ B` on a convex set,
  `‖N∘W − N∘Wf‖ ≤ A ‖W − Wf‖` and `‖D(N∘W − N∘Wf)‖ ≤ A ‖DW − DWf‖ + B ‖W − Wf‖ ‖DWf‖`.
* `nrm V = ‖V'‖⁻¹ • V` (`V' = V − V₀ e₀`): its `e₀` entry is the launch slope `λ_box = V₀/‖V'‖`
  (physical launch normal speed `a t λ_box`), its tangential part the unit direction `ω`.
  Degree `0` (`nrm_smul`), so `‖DN‖ ≤ M₁/‖V'‖`, `‖D²N‖ ≤ M₂/‖V'‖²` on `‖V‖ ≤ B ‖V'‖`
  (`nrm_fderiv_bounds`, by compactness of `{‖V'‖ = 1, ‖V‖ ≤ B}` and scaling).
* `launch_dir_dev` (target (A′) of `STATEMENT_W5B4.md` §6, launch coordinates):
  `‖N(boxW Δ) − N(frzW Δ)‖ ≤ C t ‖Δ‖`, `‖D_Δ(N∘boxW − N∘frzW)‖ ≤ C t`, plus
  `‖D_Δ(N∘boxW)‖, ‖D_Δ(N∘frzW)‖ ≤ C/‖Δ‖`, uniform in `ψ, z, Δ, t`, on `0 < ‖Δ‖ ≤ R` under the
  steep cut-off `c_T ‖Δ‖ ≤ ‖Δ'‖` (`SteepCut`) and the smallness `t K₀ R ≤ c_T/2`.
  With `t = x_j`: `|Δω|, |Δλ_box| ≤ C x_j |Δ|`, derivatives `≤ C x_j`; `|Δλ| = a t |Δλ_box|`.
* `sheet_weight_bridge` (W5b-4c): through any chart `χ` of the normalized launch vector into
  rescaled curve coordinates (`‖Dχ‖ ≤ Aχ`, `‖D²χ‖ ≤ Bχ`, `s Aχ, s Aχ², s Bχ ≤ Ā`),
  `curve_bridge_pts` gives `‖δw‖ ≤ C t ‖Δ‖` and `‖D_Δ δw‖ ≤ C t` (STATEMENT_W3 §4 form).

## Assumed (named hypotheses, not proved here)

* `#1756`'s hypotheses on `ψ`: `ψ(z,z) = 0`, `∂_yψ(z,z) = id`, `‖D²ψ(z,z)‖ ≤ M₂`, `C³` with
  `‖D³ψ‖ ≤ M₃` on the segment to `(z, z + diag(s) Δ)`. Whether `#1756`'s `D²ψ`-own bend is the
  true bend (its T1) does not matter here: only the launch-vector distance is used.
* `SteepCut`: `c_T ‖Δ‖ ≤ ‖Δ'‖` on the amplitude's support (to be checked against `#1730`'s `ζ`).
* The chart `χ` and its bounds, and both chart points in `curve_bridge_pts`'s `Kc`.

No arrival-velocity (`biFlow`) comparison is needed: plan item W5b-4a is dropped.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply bendQ frozenPsi)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchDirectionDev3D

/-! ## Part 1: a composed map at two points, by the mean value inequality on a convex set -/

section comp

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Composition bound.** If `N` and `DN` are differentiable on a convex `S` with `‖DN‖ ≤ A` and
`‖D²N‖ ≤ B` there, then for maps `W, Wf` with values in `S` at `u`:
`‖N(W u) − N(Wf u)‖ ≤ A ‖W u − Wf u‖` and the derivative of `u ↦ N(W u) − N(Wf u)` is
`≤ A ‖DW − DWf‖ + B ‖W − Wf‖ ‖DWf‖`. -/
theorem comp_dev_le {N : G → F} {W Wf : E → G} {u : E} {S : Set G} (hS : Convex ℝ S)
    (hW : W u ∈ S) (hWf : Wf u ∈ S) (hN : ∀ P ∈ S, DifferentiableAt ℝ N P)
    (hDN : ∀ P ∈ S, DifferentiableAt ℝ (fderiv ℝ N) P) {A B : ℝ}
    (hA : ∀ P ∈ S, ‖fderiv ℝ N P‖ ≤ A) (hB : ∀ P ∈ S, ‖fderiv ℝ (fderiv ℝ N) P‖ ≤ B)
    (hdW : DifferentiableAt ℝ W u) (hdWf : DifferentiableAt ℝ Wf u) :
    ‖N (W u) - N (Wf u)‖ ≤ A * ‖W u - Wf u‖ ∧
    ‖fderiv ℝ (fun u' => N (W u') - N (Wf u')) u‖ ≤
      A * ‖fderiv ℝ W u - fderiv ℝ Wf u‖ + B * ‖W u - Wf u‖ * ‖fderiv ℝ Wf u‖ := by
  have hD1 := hS.norm_image_sub_le_of_norm_fderiv_le hN hA hWf hW
  have hD2 := hS.norm_image_sub_le_of_norm_fderiv_le hDN hB hWf hW
  refine ⟨hD1, ?_⟩
  have hc1 : HasFDerivAt (fun u' => N (W u')) ((fderiv ℝ N (W u)).comp (fderiv ℝ W u)) u :=
    (hN _ hW).hasFDerivAt.comp u hdW.hasFDerivAt
  have hc2 : HasFDerivAt (fun u' => N (Wf u')) ((fderiv ℝ N (Wf u)).comp (fderiv ℝ Wf u)) u :=
    (hN _ hWf).hasFDerivAt.comp u hdWf.hasFDerivAt
  have hd : HasFDerivAt (fun u' => N (W u') - N (Wf u'))
      ((fderiv ℝ N (W u)).comp (fderiv ℝ W u) - (fderiv ℝ N (Wf u)).comp (fderiv ℝ Wf u)) u :=
    hc1.sub hc2
  rw [hd.fderiv]
  have hsplit : (fderiv ℝ N (W u)).comp (fderiv ℝ W u) - (fderiv ℝ N (Wf u)).comp (fderiv ℝ Wf u)
      = (fderiv ℝ N (W u)).comp (fderiv ℝ W u - fderiv ℝ Wf u) +
        (fderiv ℝ N (W u) - fderiv ℝ N (Wf u)).comp (fderiv ℝ Wf u) := by
    ext v
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hsplit]
  calc _ ≤ ‖fderiv ℝ N (W u)‖ * ‖fderiv ℝ W u - fderiv ℝ Wf u‖ +
          ‖fderiv ℝ N (W u) - fderiv ℝ N (Wf u)‖ * ‖fderiv ℝ Wf u‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ A * ‖fderiv ℝ W u - fderiv ℝ Wf u‖ + B * ‖W u - Wf u‖ * ‖fderiv ℝ Wf u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hA _ hW) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hD2 (norm_nonneg _))

/-- **Derivative of a homogeneous map.** If `f (c x) = d f x` near `V` (`c ≠ 0`), then
`Df(c V) = (d / c) Df(V)`. -/
theorem fderiv_homog {f : E → F} {c d : ℝ} (hc : c ≠ 0) {V : E}
    (hf : DifferentiableAt ℝ f (c • V)) (hfV : DifferentiableAt ℝ f V)
    (he : (fun x => f (c • x)) =ᶠ[𝓝 V] fun x => d • f x) :
    fderiv ℝ f (c • V) = (d / c) • fderiv ℝ f V := by
  have h1 : HasFDerivAt (fun x => f (c • x))
      ((fderiv ℝ f (c • V)).comp (c • ContinuousLinearMap.id ℝ E)) V :=
    hf.hasFDerivAt.comp V ((hasFDerivAt_id V).const_smul c)
  have h2 : HasFDerivAt (fun x => d • f x) (d • fderiv ℝ f V) V := hfV.hasFDerivAt.const_smul d
  have key := h1.unique (h2.congr_of_eventuallyEq he)
  ext v
  have hv := congrArg (fun L : E →L[ℝ] F => L (c⁻¹ • v)) key
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul] at hv
  rw [hv, smul_apply, map_smul, smul_smul, div_eq_mul_inv]

end comp

/-! ## Part 2: the tangential normalization `N V = ‖V'‖⁻¹ V` -/

/-- The tangential projection as a continuous linear map. -/
def tanL : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight e0

theorem tanL_apply (V : E3) : tanL V = tan V := by
  simp [tanL, tan]

theorem tan_smul (c : ℝ) (V : E3) : tan (c • V) = c • tan V := by
  rw [← tanL_apply, ← tanL_apply, map_smul]

theorem tan_sub (V W : E3) : tan (V - W) = tan V - tan W := by
  rw [← tanL_apply, ← tanL_apply, ← tanL_apply, map_sub]

/-- **The tangential normalization** `N V = ‖V'‖⁻¹ • V`: its `e₀` entry is the slope
`V₀ / ‖V'‖` (the launch normal speed in box units) and its tangential part is the unit tangential
direction `V' / ‖V'‖`. -/
def nrm (V : E3) : E3 := ‖tan V‖⁻¹ • V

theorem nrm_smul {c : ℝ} (hc : 0 < c) (V : E3) : nrm (c • V) = nrm V := by
  rw [nrm, nrm, tan_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul,
    mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The open cone where the tangential part does not vanish. -/
def tanCone : Set E3 := {V | tan V ≠ 0}

theorem isOpen_tanCone : IsOpen tanCone := by
  have : tanCone = {V | tanL V ≠ 0} := by ext V; simp [tanCone, tanL_apply]
  rw [this]; exact isOpen_ne_fun tanL.continuous continuous_const

theorem smul_mem_tanCone {c : ℝ} (hc : c ≠ 0) {V : E3} (hV : V ∈ tanCone) : c • V ∈ tanCone := by
  simp only [tanCone, mem_ofPred_eq, tan_smul] at hV ⊢; exact smul_ne_zero hc hV

theorem contDiffOn_nrm : ContDiffOn ℝ ∞ nrm tanCone := by
  intro V hV
  refine ContDiffAt.contDiffWithinAt ?_
  have hV' : tanL V ≠ 0 := by rwa [tanL_apply]
  have h1 : ContDiffAt ℝ ∞ (fun V : E3 => ‖tanL V‖) V :=
    (contDiffAt_norm ℝ hV').comp V tanL.contDiff.contDiffAt
  have h2 := (h1.inv (norm_ne_zero_iff.2 hV')).smul contDiffAt_id
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun W => ?_)
  simp [nrm, tanL_apply]

theorem contDiffOn_fderiv_nrm : ContDiffOn ℝ ∞ (fderiv ℝ nrm) tanCone :=
  contDiffOn_nrm.fderiv_of_isOpen isOpen_tanCone (by simp)

theorem differentiableAt_nrm {V : E3} (hV : V ∈ tanCone) : DifferentiableAt ℝ nrm V :=
  (contDiffOn_nrm.contDiffAt (isOpen_tanCone.mem_nhds hV)).differentiableAt (by simp)

theorem differentiableAt_fderiv_nrm {V : E3} (hV : V ∈ tanCone) :
    DifferentiableAt ℝ (fderiv ℝ nrm) V :=
  (contDiffOn_fderiv_nrm.contDiffAt (isOpen_tanCone.mem_nhds hV)).differentiableAt (by simp)

theorem fderiv_nrm_smul {c : ℝ} (hc : 0 < c) {V : E3} (hV : V ∈ tanCone) :
    fderiv ℝ nrm (c • V) = (1 / c) • fderiv ℝ nrm V :=
  fderiv_homog hc.ne' (differentiableAt_nrm (smul_mem_tanCone hc.ne' hV))
    (differentiableAt_nrm hV) (Eventually.of_forall fun x => by simp [nrm_smul hc])

theorem fderiv_fderiv_nrm_smul {c : ℝ} (hc : 0 < c) {V : E3} (hV : V ∈ tanCone) :
    fderiv ℝ (fderiv ℝ nrm) (c • V) = (1 / c / c) • fderiv ℝ (fderiv ℝ nrm) V :=
  fderiv_homog hc.ne' (differentiableAt_fderiv_nrm (smul_mem_tanCone hc.ne' hV))
    (differentiableAt_fderiv_nrm hV)
    (by filter_upwards [isOpen_tanCone.mem_nhds hV] with x hx using fderiv_nrm_smul hc hx)

-- `NormSMulClass ℝ (E3 →L E3 →L E3)` needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3 in
/-- **Degree `0` / `−1` / `−2` bounds.** On the cone `‖V‖ ≤ B ‖V'‖`, `V' ≠ 0`:
`‖DN(V)‖ ≤ M₁ / ‖V'‖` and `‖D²N(V)‖ ≤ M₂ / ‖V'‖²`. -/
theorem nrm_fderiv_bounds (B : ℝ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ V : E3, tan V ≠ 0 → ‖V‖ ≤ B * ‖tan V‖ →
      ‖fderiv ℝ nrm V‖ ≤ M₁ / ‖tan V‖ ∧ ‖fderiv ℝ (fderiv ℝ nrm) V‖ ≤ M₂ / ‖tan V‖ ^ 2 := by
  set K : Set E3 := {V | ‖tan V‖ = 1} ∩ Metric.closedBall 0 B
  have hK : IsCompact K := by
    have hc : IsClosed {V : E3 | ‖tan V‖ = 1} := by
      have : {V : E3 | ‖tan V‖ = 1} = {V | ‖tanL V‖ = 1} := by ext V; simp [tanL_apply]
      rw [this]; exact isClosed_eq (continuous_norm.comp tanL.continuous) continuous_const
    exact (isCompact_closedBall 0 B).inter_left hc
  have hKU : K ⊆ tanCone := fun V hV => by
    have h1 := hV.1; simp only [mem_ofPred_eq] at h1
    change tan V ≠ 0
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_nrm.continuousOn_fderiv_of_isOpen isOpen_tanCone (by simp)).mono hKU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_fderiv_nrm.continuousOn_fderiv_of_isOpen isOpen_tanCone (by simp)).mono hKU)
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun V hV hVB => ?_⟩
  set r := ‖tan V‖
  have hr : 0 < r := norm_pos_iff.2 hV
  set V' := r⁻¹ • V
  have hVV : V = r • V' := by simp [V', smul_smul, mul_inv_cancel₀ hr.ne']
  have hV'K : V' ∈ K := by
    refine ⟨?_, ?_⟩
    · change ‖tan (r⁻¹ • V)‖ = 1
      rw [tan_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr, inv_mul_le_iff₀ hr]
      linarith [mul_comm B r]
  have hV'U := hKU hV'K
  constructor
  · rw [hVV, fderiv_nrm_smul hr hV'U, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / r * ‖fderiv ℝ nrm V'‖ ≤ 1 / r * max C₁ 0 :=
          mul_le_mul_of_nonneg_left ((hC₁ V' hV'K).trans (le_max_left _ _)) (by positivity)
      _ = max C₁ 0 / r := by ring
  · rw [hVV, fderiv_fderiv_nrm_smul hr hV'U, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc 1 / r / r * ‖fderiv ℝ (fderiv ℝ nrm) V'‖ ≤ 1 / r / r * max C₂ 0 :=
          mul_le_mul_of_nonneg_left ((hC₂ V' hV'K).trans (le_max_left _ _)) (by positivity)
      _ = max C₂ 0 / r ^ 2 := by ring

/-! ## Part 2b: linear-in-slope constants for `N`

`N` commutes with the slope rescaling `T_c V = (c V₀) e₀ + V'` (`nrm_tsc`), and `T_{1/B}` maps the
cone `‖V‖ ≤ B ‖V'‖` into the fixed cone `‖V‖ ≤ 2 ‖V'‖`. So `nrm_fderiv_bounds 2` gives
`‖DN‖ ≤ M₁ B / ‖V'‖`, `‖D²N‖ ≤ M₂ B / ‖V'‖²` with `M₁, M₂` ABSOLUTE (`nrm_fderiv_bounds_lin`):
the constants grow linearly in the slope bound `B`, not through a `B`-dependent compactness. -/

/-- The slope rescaling `T_c V = (c V₀) e₀ + V'`. -/
def tsc (c : ℝ) : E3 →L[ℝ] E3 :=
  c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight e0 + tanL

theorem tsc_apply (c : ℝ) (V : E3) : tsc c V = (c * V 0) • e0 + tan V := by
  simp [tsc, tanL_apply, smul_smul]

theorem tan_tsc (c : ℝ) (V : E3) : tan (tsc c V) = tan V := by
  rw [tsc_apply, ← tanL_apply, map_add, map_smul, tanL_apply, tanL_apply, tan_e0, smul_zero,
    zero_add, tan_tan]

theorem tsc_apply_zero (c : ℝ) (V : E3) : tsc c V 0 = c * V 0 := by
  simp [tsc_apply, tan_apply_zero, e0_apply]

theorem tsc_tsc (c d : ℝ) (V : E3) : tsc c (tsc d V) = tsc (c * d) V := by
  ext i; fin_cases i <;> simp [tsc_apply, tan, e0_apply, mul_assoc]

theorem tsc_one (V : E3) : tsc 1 V = V := by
  ext i; fin_cases i <;> simp [tsc_apply, tan]

theorem norm_tsc_apply_le (c : ℝ) (V : E3) : ‖tsc c V‖ ≤ (|c| + 1) * ‖V‖ := by
  rw [tsc_apply]
  calc _ ≤ ‖(c * V 0) • e0‖ + ‖tan V‖ := norm_add_le _ _
    _ ≤ |c| * ‖V‖ + ‖V‖ := by
        rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul]
        gcongr
        · exact abs_apply_le V 0
        · exact norm_tan_le V
    _ = _ := by ring

theorem norm_tsc_le (c : ℝ) : ‖tsc c‖ ≤ |c| + 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_tsc_apply_le c)

theorem nrm_tsc (c : ℝ) (V : E3) : nrm (tsc c V) = tsc c (nrm V) := by
  rw [nrm, nrm, tan_tsc, map_smul]

theorem nrm_conj {c : ℝ} (hc : c ≠ 0) : (fun V => tsc c (nrm (tsc c⁻¹ V))) = nrm := by
  funext V; rw [← nrm_tsc, tsc_tsc, mul_inv_cancel₀ hc, tsc_one]

theorem tsc_mem_tanCone (c : ℝ) {V : E3} (hV : V ∈ tanCone) : tsc c V ∈ tanCone := by
  change tan (tsc c V) ≠ 0; rw [tan_tsc]; exact hV

theorem fderiv_nrm_conj {c : ℝ} (hc : c ≠ 0) {V : E3} (hV : V ∈ tanCone) :
    fderiv ℝ nrm V = (tsc c).comp ((fderiv ℝ nrm (tsc c⁻¹ V)).comp (tsc c⁻¹)) := by
  have h := (tsc c).hasFDerivAt.comp V
    ((differentiableAt_nrm (tsc_mem_tanCone c⁻¹ hV)).hasFDerivAt.comp V (tsc c⁻¹).hasFDerivAt)
  rw [show (⇑(tsc c) ∘ nrm ∘ ⇑(tsc c⁻¹)) = nrm from nrm_conj hc] at h
  exact h.fderiv

/-- Conjugation `A ↦ T_c ∘ A ∘ T_{c⁻¹}` on operators. -/
def conjL (c : ℝ) : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
  (ContinuousLinearMap.compL ℝ E3 E3 E3 (tsc c)).comp
    ((ContinuousLinearMap.compL ℝ E3 E3 E3).flip (tsc c⁻¹))

theorem conjL_apply (c : ℝ) (A : E3 →L[ℝ] E3) :
    conjL c A = (tsc c).comp (A.comp (tsc c⁻¹)) := rfl

set_option maxSynthPendingDepth 3 in
theorem norm_conjL_le (c : ℝ) : ‖conjL c‖ ≤ ‖tsc c‖ * ‖tsc c⁻¹‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
  rw [conjL_apply]
  calc _ ≤ ‖tsc c‖ * ‖A.comp (tsc c⁻¹)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖tsc c‖ * (‖A‖ * ‖tsc c⁻¹‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

theorem fderiv_fderiv_nrm_conj {c : ℝ} (hc : c ≠ 0) {V : E3} (hV : V ∈ tanCone) :
    fderiv ℝ (fderiv ℝ nrm) V =
      (conjL c).comp ((fderiv ℝ (fderiv ℝ nrm) (tsc c⁻¹ V)).comp (tsc c⁻¹)) := by
  have h := (conjL c).hasFDerivAt.comp V
    ((differentiableAt_fderiv_nrm (tsc_mem_tanCone c⁻¹ hV)).hasFDerivAt.comp V
      (tsc c⁻¹).hasFDerivAt)
  refine (h.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_tanCone.mem_nhds hV] with W hW
  simp only [Function.comp_apply, conjL_apply]
  exact fderiv_nrm_conj hc hW

set_option maxSynthPendingDepth 3 in
/-- **Linear-in-slope bounds.** With absolute constants `M₁, M₂` (no dependence on `B`): on the
cone `‖V‖ ≤ B ‖V'‖`, `B ≥ 1`, `‖DN(V)‖ ≤ M₁ B / ‖V'‖` and `‖D²N(V)‖ ≤ M₂ B / ‖V'‖²`. -/
theorem nrm_fderiv_bounds_lin :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ B : ℝ, 1 ≤ B → ∀ V : E3, tan V ≠ 0 →
      ‖V‖ ≤ B * ‖tan V‖ →
      ‖fderiv ℝ nrm V‖ ≤ M₁ * B / ‖tan V‖ ∧
        ‖fderiv ℝ (fderiv ℝ nrm) V‖ ≤ M₂ * B / ‖tan V‖ ^ 2 := by
  obtain ⟨m₁, m₂, hm₁, hm₂, hb⟩ := nrm_fderiv_bounds 2
  refine ⟨4 * m₁, 8 * m₂, by positivity, by positivity, fun B hB V hV hVB => ?_⟩
  have hB0 : 0 < B := by linarith
  have hBne : B ≠ 0 := hB0.ne'
  set r := ‖tan V‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hV
  set W := tsc B⁻¹ V with hW
  have htW : tan W = tan V := tan_tsc _ _
  have hWV : W ∈ tanCone := tsc_mem_tanCone _ hV
  have hWB : ‖W‖ ≤ 2 * ‖tan W‖ := by
    rw [htW, hW, tsc_apply]
    calc _ ≤ ‖(B⁻¹ * V 0) • e0‖ + ‖tan V‖ := norm_add_le _ _
      _ ≤ B⁻¹ * (B * r) + r := by
          rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hB0]
          gcongr
          exact (abs_apply_le V 0).trans hVB
      _ = 2 * r := by field_simp; ring
  obtain ⟨b1, b2⟩ := hb W (by rw [htW]; exact hV) hWB
  rw [htW] at b1 b2
  have hT : ‖tsc B‖ ≤ 2 * B := by
    have := norm_tsc_le B; rw [abs_of_pos hB0] at this; linarith
  have hS : ‖tsc B⁻¹‖ ≤ 2 := by
    have := norm_tsc_le B⁻¹
    rw [abs_of_pos (inv_pos.2 hB0)] at this
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    linarith
  constructor
  · rw [fderiv_nrm_conj hBne hV]
    calc _ ≤ ‖tsc B‖ * (‖fderiv ℝ nrm W‖ * ‖tsc B⁻¹‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (2 * B) * (m₁ / r * 2) := by gcongr
      _ = 4 * m₁ * B / r := by ring
  · rw [fderiv_fderiv_nrm_conj hBne hV]
    have hL : ‖conjL B‖ ≤ 2 * B * 2 :=
      (norm_conjL_le B).trans (mul_le_mul hT hS (norm_nonneg _) (by positivity))
    calc _ ≤ ‖conjL B‖ * (‖fderiv ℝ (fderiv ℝ nrm) W‖ * ‖tsc B⁻¹‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (2 * B * 2) * (m₂ / r ^ 2 * 2) := by gcongr
      _ = 8 * m₂ * B / r ^ 2 := by ring

/-! ## Part 3: the launch-direction deviation, true vs own-bend frozen launch map -/

/-- **Pointwise normalized deviation.** For `Wf` with the tangential part of the identity at `Δ`,
`‖Wf Δ‖ ≤ Bf ‖Δ'‖` and `‖W Δ − Wf Δ‖ ≤ ‖Δ'‖ / 2`: the normalized launch vectors differ by
`≤ (2 M₁ / ‖Δ'‖) ‖W − Wf‖`, and the derivative of the difference by
`≤ (2 M₁ / ‖Δ'‖) ‖DW − DWf‖ + (4 M₂ / ‖Δ'‖²) ‖W − Wf‖ ‖DWf‖`. -/
theorem nrm_dev_pt_of {Bf M₁ M₂ : ℝ} (h1 : 0 ≤ M₁) (h2 : 0 ≤ M₂)
    (hb : ∀ V : E3, tan V ≠ 0 → ‖V‖ ≤ (2 * Bf + 1) * ‖tan V‖ →
      ‖fderiv ℝ nrm V‖ ≤ M₁ / ‖tan V‖ ∧ ‖fderiv ℝ (fderiv ℝ nrm) V‖ ≤ M₂ / ‖tan V‖ ^ 2) :
    ∀ (W Wf : E3 → E3) (Δ : E3),
      tan (Wf Δ) = tan Δ → tan Δ ≠ 0 → ‖Wf Δ‖ ≤ Bf * ‖tan Δ‖ →
      ‖W Δ - Wf Δ‖ ≤ ‖tan Δ‖ / 2 →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ * ‖W Δ - Wf Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤
        2 * M₁ / ‖tan Δ‖ * ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ +
          4 * M₂ / ‖tan Δ‖ ^ 2 * ‖W Δ - Wf Δ‖ * ‖fderiv ℝ Wf Δ‖ ∧
      ‖fderiv ℝ nrm (W Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ ∧ ‖fderiv ℝ nrm (Wf Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ := by
  intro W Wf Δ htan hΔ hBf hε hdW hdWf
  set r := ‖tan Δ‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hΔ
  have hBf0 : 0 ≤ Bf := by
    have := (norm_nonneg (Wf Δ)).trans hBf
    exact le_of_mul_le_mul_right (by simpa using this) hr
  set S := Metric.closedBall (Wf Δ) (r / 2)
  have hP : ∀ P ∈ S, r / 2 ≤ ‖tan P‖ ∧ ‖P‖ ≤ (2 * Bf + 1) * ‖tan P‖ := by
    intro P hPS
    rw [Metric.mem_closedBall, dist_eq_norm] at hPS
    have h3 : ‖tan (P - Wf Δ)‖ ≤ r / 2 := (norm_tan_le _).trans hPS
    have he : tan Δ = tan P - tan (P - Wf Δ) := by rw [tan_sub, htan]; abel
    have h4 : r / 2 ≤ ‖tan P‖ := by
      have : r ≤ ‖tan P‖ + ‖tan (P - Wf Δ)‖ := by
        rw [hrdef, he]; exact norm_sub_le _ _
      linarith
    refine ⟨h4, ?_⟩
    have h5 : ‖P‖ ≤ ‖Wf Δ‖ + ‖P - Wf Δ‖ := by
      calc ‖P‖ = ‖Wf Δ + (P - Wf Δ)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    calc ‖P‖ ≤ Bf * r + r / 2 := by linarith
      _ = (2 * Bf + 1) * (r / 2) := by ring
      _ ≤ (2 * Bf + 1) * ‖tan P‖ := mul_le_mul_of_nonneg_left h4 (by linarith)
  have hU : ∀ P ∈ S, P ∈ tanCone := fun P hP' => by
    have := (hP P hP').1
    change tan P ≠ 0
    intro h0
    rw [h0, norm_zero] at this
    linarith
  have hA : ∀ P ∈ S, ‖fderiv ℝ nrm P‖ ≤ 2 * M₁ / r := fun P hP' => by
    obtain ⟨h4, h5⟩ := hP P hP'
    calc _ ≤ M₁ / ‖tan P‖ := (hb P (hU P hP') h5).1
      _ ≤ M₁ / (r / 2) := div_le_div_of_nonneg_left h1 (by positivity) h4
      _ = 2 * M₁ / r := by field_simp
  have hB : ∀ P ∈ S, ‖fderiv ℝ (fderiv ℝ nrm) P‖ ≤ 4 * M₂ / r ^ 2 := fun P hP' => by
    obtain ⟨h4, h5⟩ := hP P hP'
    calc _ ≤ M₂ / ‖tan P‖ ^ 2 := (hb P (hU P hP') h5).2
      _ ≤ M₂ / (r / 2) ^ 2 :=
          div_le_div_of_nonneg_left h2 (by positivity) (pow_le_pow_left₀ (by positivity) h4 2)
      _ = 4 * M₂ / r ^ 2 := by field_simp; ring
  have hW : W Δ ∈ S := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hε
  have hWf : Wf Δ ∈ S := Metric.mem_closedBall_self (by positivity)
  obtain ⟨c1, c2⟩ := comp_dev_le (convex_closedBall _ _) hW hWf
    (fun P hP => differentiableAt_nrm (hU P hP)) (fun P hP => differentiableAt_fderiv_nrm (hU P hP))
    hA hB hdW hdWf
  exact ⟨c1, c2, hA _ hW, hA _ hWf⟩

theorem nrm_dev_pt (Bf : ℝ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ (W Wf : E3 → E3) (Δ : E3),
      tan (Wf Δ) = tan Δ → tan Δ ≠ 0 → ‖Wf Δ‖ ≤ Bf * ‖tan Δ‖ →
      ‖W Δ - Wf Δ‖ ≤ ‖tan Δ‖ / 2 →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ * ‖W Δ - Wf Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤
        2 * M₁ / ‖tan Δ‖ * ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ +
          4 * M₂ / ‖tan Δ‖ ^ 2 * ‖W Δ - Wf Δ‖ * ‖fderiv ℝ Wf Δ‖ ∧
      ‖fderiv ℝ nrm (W Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ ∧ ‖fderiv ℝ nrm (Wf Δ)‖ ≤ 2 * M₁ / ‖tan Δ‖ := by
  obtain ⟨M₁, M₂, h1, h2, hb⟩ := nrm_fderiv_bounds (2 * Bf + 1)
  exact ⟨M₁, M₂, h1, h2, nrm_dev_pt_of h1 h2 hb⟩

/-- The true inverse launch map in box units, `Δ ↦ diag(s)⁻¹ ψ(z, z + diag(s) Δ)`. -/
def boxW (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 :=
  diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ))

/-- The own-bend frozen inverse launch map in box units, `Δ ↦ Δ − Q(Δ) e₀`. -/
def frzW (a₁ a₂ b : ℝ) (Δ : E3) : E3 := frozenPsi a₁ a₂ b 0 Δ

theorem tan_frzW (a₁ a₂ b : ℝ) (Δ : E3) : tan (frzW a₁ a₂ b Δ) = tan Δ := by
  rw [frzW, frozenPsi, sub_zero, tan_sub, tan_smul, tan_e0, smul_zero, sub_zero]

theorem abs_bendQ_le (a₁ a₂ b : ℝ) (w : E3) :
    |bendQ a₁ a₂ b w| ≤ (|a₁| + 2 * |b| + |a₂|) * ‖w‖ ^ 2 := by
  have e1 : |w 1| ≤ ‖w‖ := abs_apply_le w 1
  have e2 : |w 2| ≤ ‖w‖ := abs_apply_le w 2
  simp only [bendQ, MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm]
  calc |a₁ * w 1 ^ 2 + 2 * b * w 1 * w 2 + a₂ * w 2 ^ 2|
      ≤ |a₁ * w 1 ^ 2| + |2 * b * w 1 * w 2| + |a₂ * w 2 ^ 2| := abs_add_three _ _ _
    _ = |a₁| * |w 1| ^ 2 + 2 * |b| * |w 1| * |w 2| + |a₂| * |w 2| ^ 2 := by
        simp only [abs_mul, abs_pow, abs_two]
    _ ≤ |a₁| * ‖w‖ ^ 2 + 2 * |b| * ‖w‖ * ‖w‖ + |a₂| * ‖w‖ ^ 2 := by gcongr
    _ = _ := by ring

theorem norm_frzW_le (a₁ a₂ b : ℝ) (Δ : E3) :
    ‖frzW a₁ a₂ b Δ‖ ≤ ‖Δ‖ + (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ ^ 2 := by
  rw [frzW, frozenPsi, sub_zero]
  calc _ ≤ ‖Δ‖ + ‖bendQ a₁ a₂ b Δ • e0‖ := norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]; gcongr; exact abs_bendQ_le _ _ _ _

theorem norm_fderiv_bendQ_le (a₁ a₂ b : ℝ) (Δ : E3) :
    ‖fderiv ℝ (bendQ a₁ a₂ b) Δ‖ ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [fderiv_bendQ_apply, bendPol, Real.norm_eq_abs]
  have d1 : |Δ 1| ≤ ‖Δ‖ := abs_apply_le Δ 1
  have d2 : |Δ 2| ≤ ‖Δ‖ := abs_apply_le Δ 2
  have k1 : |h 1| ≤ ‖h‖ := abs_apply_le h 1
  have k2 : |h 2| ≤ ‖h‖ := abs_apply_le h 2
  calc |2 * a₁ * Δ 1 * h 1 + 2 * b * (Δ 1 * h 2 + Δ 2 * h 1) + 2 * a₂ * Δ 2 * h 2|
      ≤ |2 * a₁ * Δ 1 * h 1| + |2 * b * (Δ 1 * h 2 + Δ 2 * h 1)| + |2 * a₂ * Δ 2 * h 2| :=
        abs_add_three _ _ _
    _ ≤ 2 * |a₁| * |Δ 1| * |h 1| + 2 * |b| * (|Δ 1| * |h 2| + |Δ 2| * |h 1|) +
          2 * |a₂| * |Δ 2| * |h 2| := by
        simp only [abs_mul, abs_two]
        gcongr
        exact (abs_add_le _ _).trans (by simp only [abs_mul]; rfl)
    _ ≤ 2 * |a₁| * ‖Δ‖ * ‖h‖ + 2 * |b| * (‖Δ‖ * ‖h‖ + ‖Δ‖ * ‖h‖) +
          2 * |a₂| * ‖Δ‖ * ‖h‖ := by gcongr
    _ = _ := by ring

theorem hasFDerivAt_frzW (a₁ a₂ b : ℝ) (Δ : E3) :
    HasFDerivAt (frzW a₁ a₂ b)
      (ContinuousLinearMap.id ℝ E3 - (fderiv ℝ (bendQ a₁ a₂ b) Δ).smulRight e0) Δ := by
  have h := (hasFDerivAt_id Δ).sub
    ((hasFDerivAt_bendQ a₁ a₂ b Δ).differentiableAt.hasFDerivAt.smul_const e0)
  convert h using 1
  funext Δ'
  simp [frzW, frozenPsi]

theorem norm_fderiv_frzW_le (a₁ a₂ b : ℝ) (Δ : E3) :
    ‖fderiv ℝ (frzW a₁ a₂ b) Δ‖ ≤ 1 + 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
  rw [(hasFDerivAt_frzW a₁ a₂ b Δ).fderiv]
  calc _ ≤ ‖ContinuousLinearMap.id ℝ E3‖ + ‖(fderiv ℝ (bendQ a₁ a₂ b) Δ).smulRight e0‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_e0, mul_one]
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact norm_fderiv_bendQ_le _ _ _ _

theorem hasFDerivAt_boxW {ψ : E3 × E3 → E3} {z Δ : E3} {a t : ℝ}
    (hd : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)) :
    HasFDerivAt (boxW ψ z a t)
      ((LinearMap.toContinuousLinearMap (diagLin (fun i => (boxScaleA a t i)⁻¹))).comp
        ((fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)).comp
          ((ContinuousLinearMap.inr ℝ E3 E3).comp
            (LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t)))))) Δ := by
  set L := LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t))
  have hin : HasFDerivAt
      (fun Δ' : E3 => ((z, z) : E3 × E3) + (ContinuousLinearMap.inr ℝ E3 E3).comp L Δ')
      ((ContinuousLinearMap.inr ℝ E3 E3).comp L) Δ :=
    ((ContinuousLinearMap.inr ℝ E3 E3).comp L).hasFDerivAt.const_add _
  have hpt : ((z, z) : E3 × E3) + (ContinuousLinearMap.inr ℝ E3 E3).comp L Δ =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp [L]
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ))
      (((z, z) : E3 × E3) + (ContinuousLinearMap.inr ℝ E3 E3).comp L Δ) := by
    rw [hpt]; exact hd.hasFDerivAt
  have h := (LinearMap.toContinuousLinearMap
    (diagLin (fun i => (boxScaleA a t i)⁻¹))).hasFDerivAt.comp Δ (hψ.comp Δ hin)
  convert h using 1
  funext Δ'
  simp only [boxW, Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  congr 2
  ext <;> simp [L]

theorem fderiv_boxW_apply {ψ : E3 × E3 → E3} {z Δ : E3} {a t : ℝ}
    (hd : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)) (h : E3) :
    fderiv ℝ (boxW ψ z a t) Δ h = diagLin (fun i => (boxScaleA a t i)⁻¹)
      (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) ((0 : E3), diagLin (boxScaleA a t) h)) := by
  rw [(hasFDerivAt_boxW hd).fderiv]
  rfl

theorem norm_ei (i : Fin 3) : ‖ei i‖ = 1 := by simp [ei]

theorem abs_bil_le {ψ : E3 × E3 → E3} {z : E3} {M₂ : ℝ}
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂) (i j : Fin 3) :
    |bil ψ z (ei i) (ei j) 0| ≤ M₂ :=
  (abs_apply_le _ 0).trans ((norm_bil_le ψ z _ _).trans (by simp [norm_ei, hM₂]))

/-- The own-bend coefficients are bounded by `‖D²ψ(z,z)‖`: `|A₁| + 2|B| + |A₂| ≤ 2 M₂ / a`. -/
theorem own_coef_le {ψ : E3 × E3 → E3} {z : E3} {a M₂ : ℝ} (ha : 0 < a)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂) :
    |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z| ≤ 2 * M₂ / a := by
  have h11 := abs_bil_le hM₂ 1 1
  have h22 := abs_bil_le hM₂ 2 2
  have h12 := abs_bil_le hM₂ 1 2
  have h21 := abs_bil_le hM₂ 2 1
  have hb : |bil ψ z (ei 1) (ei 2) 0 + bil ψ z (ei 2) (ei 1) 0| ≤ 2 * M₂ :=
    (abs_add_le _ _).trans (by linarith)
  simp only [ownA₁, ownA₂, ownB, abs_mul, abs_neg, abs_div, abs_one,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * a), abs_of_pos (by positivity : (0 : ℝ) < 4 * a)]
  have e1 : 1 / (2 * a) * |bil ψ z (ei 1) (ei 1) 0| ≤ 1 / (2 * a) * M₂ := by gcongr
  have e2 : 1 / (2 * a) * |bil ψ z (ei 2) (ei 2) 0| ≤ 1 / (2 * a) * M₂ := by gcongr
  have e3 : 1 / (4 * a) * |bil ψ z (ei 1) (ei 2) 0 + bil ψ z (ei 2) (ei 1) 0| ≤
      1 / (4 * a) * (2 * M₂) := by gcongr
  calc _ ≤ 1 / (2 * a) * M₂ + 2 * (1 / (4 * a) * (2 * M₂)) + 1 / (2 * a) * M₂ := by linarith
    _ = 2 * M₂ / a := by field_simp; ring

/-- The explicit constant of `dir_core_of`, in the normalization constants `N₁, N₂` of
`nrm_dev_pt_of` and the steep constant `c_T`. -/
def dcC (a cT R KQ K₀ K₁ N₁ N₂ : ℝ) : ℝ :=
  (2 * N₁ * K₀ / cT + 2 * N₁ * K₁ / cT + 4 * N₂ * K₀ * (1 + 2 * KQ * R) / cT ^ 2) +
    2 * N₁ * (1 + 2 * KQ * R + K₁ * R / a) / cT

theorem dcC_nonneg {a cT R KQ K₀ K₁ N₁ N₂ : ℝ} (ha : 0 < a) (hcT : 0 < cT) (hR : 0 ≤ R)
    (hKQ0 : 0 ≤ KQ) (hK₀0 : 0 ≤ K₀) (hK₁0 : 0 ≤ K₁) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    0 ≤ dcC a cT R KQ K₀ K₁ N₁ N₂ := by
  unfold dcC; positivity

/-- **Core estimate, explicit constant.** For abstract `W, Wf` with the numeric inputs that
`#1756` (`box_model_le`, `box_model_fderiv_le`) and the frozen model supply, and ANY normalization
constants `N₁, N₂` valid on the cone of `nrm_dev_pt_of`: the constant is `dcC … N₁ N₂`. -/
theorem dir_core_of {a cT R KQ K₀ K₁ N₁ N₂ : ℝ} (ha : 0 < a) (hcT : 0 < cT) (hR : 0 ≤ R)
    (hKQ0 : 0 ≤ KQ) (hK₀0 : 0 ≤ K₀) (hK₁0 : 0 ≤ K₁) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hpt : ∀ (W Wf : E3 → E3) (Δ : E3),
      tan (Wf Δ) = tan Δ → tan Δ ≠ 0 → ‖Wf Δ‖ ≤ (1 + KQ * R) / cT * ‖tan Δ‖ →
      ‖W Δ - Wf Δ‖ ≤ ‖tan Δ‖ / 2 →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖ * ‖W Δ - Wf Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤
        2 * N₁ / ‖tan Δ‖ * ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ +
          4 * N₂ / ‖tan Δ‖ ^ 2 * ‖W Δ - Wf Δ‖ * ‖fderiv ℝ Wf Δ‖ ∧
      ‖fderiv ℝ nrm (W Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖ ∧ ‖fderiv ℝ nrm (Wf Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖) :
    ∀ (W Wf : E3 → E3) (Δ : E3) (t : ℝ), 0 < t → a * t ≤ 1 → t * (K₀ * R) ≤ cT / 2 →
      Δ ≠ 0 → cT * ‖Δ‖ ≤ ‖tan Δ‖ → ‖Δ‖ ≤ R →
      tan (Wf Δ) = tan Δ → ‖Wf Δ‖ ≤ (1 + KQ * R) * ‖Δ‖ → ‖fderiv ℝ Wf Δ‖ ≤ 1 + 2 * KQ * R →
      ‖W Δ - Wf Δ‖ ≤ t * K₀ * ‖Δ‖ ^ 2 → ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ ≤ t * K₁ * ‖Δ‖ →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ dcC a cT R KQ K₀ K₁ N₁ N₂ * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤ dcC a cT R KQ K₀ K₁ N₁ N₂ * t ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ')) Δ‖ ≤ dcC a cT R KQ K₀ K₁ N₁ N₂ / ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (Wf Δ')) Δ‖ ≤ dcC a cT R KQ K₀ K₁ N₁ N₂ / ‖Δ‖ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (W Δ')) Δ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (Wf Δ')) Δ := by
  set C₀ := 2 * N₁ * K₀ / cT + 2 * N₁ * K₁ / cT + 4 * N₂ * K₀ * (1 + 2 * KQ * R) / cT ^ 2
  set C₁ := 2 * N₁ * (1 + 2 * KQ * R + K₁ * R / a) / cT
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  rw [show dcC a cT R KQ K₀ K₁ N₁ N₂ = C₀ + C₁ from rfl]
  intro W Wf Δ t ht hat hsmall hΔ0 hsteep hΔR htanf hWf2 hDWf hε hε' hdW hdWf
  set d := ‖Δ‖ with hd
  set r := ‖tan Δ‖ with hr
  have hd0 : 0 < d := norm_pos_iff.2 hΔ0
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hsteep
  have htan0 : tan Δ ≠ 0 := norm_pos_iff.1 hrpos
  have hWf_le : ‖Wf Δ‖ ≤ (1 + KQ * R) / cT * r := by
    calc ‖Wf Δ‖ ≤ (1 + KQ * R) * d := hWf2
      _ = (1 + KQ * R) / cT * (cT * d) := by field_simp
      _ ≤ (1 + KQ * R) / cT * r := by gcongr
  have hsm : ‖W Δ - Wf Δ‖ ≤ r / 2 := by
    calc ‖W Δ - Wf Δ‖ ≤ t * K₀ * d ^ 2 := hε
      _ ≤ t * K₀ * (R * d) := by
          gcongr; rw [pow_two]; exact mul_le_mul_of_nonneg_right hΔR hd0.le
      _ = t * (K₀ * R) * d := by ring
      _ ≤ cT / 2 * d := mul_le_mul_of_nonneg_right hsmall hd0.le
      _ ≤ r / 2 := by linarith
  obtain ⟨v1, v2, v3, v4⟩ := hpt W Wf Δ htanf htan0 hWf_le hsm hdW hdWf
  have hrd : cT * d ≤ r := hsteep
  have i1 : 2 * N₁ / r ≤ 2 * N₁ / (cT * d) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hrd
  have i2 : 4 * N₂ / r ^ 2 ≤ 4 * N₂ / (cT * d) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hrd 2)
  have i3 : 2 * N₁ / r ≤ 2 * N₁ / cT / d := by
    rw [div_div]; exact i1
  have hval : ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ C₀ * t * d := by
    calc _ ≤ 2 * N₁ / r * ‖W Δ - Wf Δ‖ := v1
      _ ≤ 2 * N₁ / (cT * d) * (t * K₀ * d ^ 2) := by gcongr
      _ = 2 * N₁ * K₀ / cT * t * d := by field_simp
      _ ≤ C₀ * t * d := by
          gcongr; nlinarith [show 0 ≤ 2 * N₁ * K₁ / cT by positivity,
            show 0 ≤ 4 * N₂ * K₀ * (1 + 2 * KQ * R) / cT ^ 2 by positivity]
  have hder : ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤ C₀ * t := by
    calc _ ≤ 2 * N₁ / r * ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ +
          4 * N₂ / r ^ 2 * ‖W Δ - Wf Δ‖ * ‖fderiv ℝ Wf Δ‖ := v2
      _ ≤ 2 * N₁ / (cT * d) * (t * K₁ * d) +
          4 * N₂ / (cT * d) ^ 2 * (t * K₀ * d ^ 2) * (1 + 2 * KQ * R) := by gcongr
      _ = (2 * N₁ * K₁ / cT + 4 * N₂ * K₀ * (1 + 2 * KQ * R) / cT ^ 2) * t := by
          field_simp
      _ ≤ C₀ * t := by
          have : 0 ≤ 2 * N₁ * K₀ / cT := by positivity
          exact mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) ht.le
  have hDW : ‖fderiv ℝ W Δ‖ ≤ 1 + 2 * KQ * R + K₁ * R / a := by
    have ht' : t ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
    calc ‖fderiv ℝ W Δ‖ = ‖fderiv ℝ Wf Δ + (fderiv ℝ W Δ - fderiv ℝ Wf Δ)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖fderiv ℝ Wf Δ‖ + ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ := norm_add_le _ _
      _ ≤ (1 + 2 * KQ * R) + 1 / a * K₁ * R := by
          gcongr
          calc ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ ≤ t * K₁ * d := hε'
            _ ≤ 1 / a * K₁ * R := by gcongr
      _ = _ := by ring
  have hcomp : ∀ (V : E3 → E3), DifferentiableAt ℝ V Δ →
      ‖fderiv ℝ nrm (V Δ)‖ ≤ 2 * N₁ / r → ‖fderiv ℝ V Δ‖ ≤ 1 + 2 * KQ * R + K₁ * R / a →
      V Δ ∈ tanCone → ‖fderiv ℝ (fun Δ' => nrm (V Δ')) Δ‖ ≤ C₁ / d := by
    intro V hV hN hDV hVc
    have hc : HasFDerivAt (fun Δ' => nrm (V Δ')) ((fderiv ℝ nrm (V Δ)).comp (fderiv ℝ V Δ)) Δ :=
      (differentiableAt_nrm hVc).hasFDerivAt.comp Δ hV.hasFDerivAt
    rw [hc.fderiv]
    calc _ ≤ ‖fderiv ℝ nrm (V Δ)‖ * ‖fderiv ℝ V Δ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * N₁ / cT / d * (1 + 2 * KQ * R + K₁ * R / a) := by
          gcongr
          exact hN.trans i3
      _ = C₁ / d := by simp only [C₁]; field_simp
  have hWc : W Δ ∈ tanCone := by
    change tan (W Δ) ≠ 0
    intro h0
    have : tan (Wf Δ) = tan (W Δ) - tan (W Δ - Wf Δ) := by rw [tan_sub]; abel
    rw [h0, zero_sub, htanf] at this
    have h5 := (norm_tan_le (W Δ - Wf Δ)).trans hsm
    rw [← norm_neg, ← this] at h5
    linarith
  have hWfc : Wf Δ ∈ tanCone := by
    change tan (Wf Δ) ≠ 0
    rw [htanf]; exact htan0
  refine ⟨?_, ?_, ?_, ?_, (differentiableAt_nrm hWc).comp Δ hdW,
    (differentiableAt_nrm hWfc).comp Δ hdWf⟩
  · exact hval.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) ht.le) hd0.le)
  · exact hder.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) ht.le)
  · exact (hcomp W hdW v3 hDW hWc).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀) hd0.le)
  · have hDWf' : ‖fderiv ℝ Wf Δ‖ ≤ 1 + 2 * KQ * R + K₁ * R / a := by
      have : 0 ≤ K₁ * R / a := by positivity
      linarith
    exact (hcomp Wf hdWf v4 hDWf' hWfc).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀) hd0.le)


/-- **Core estimate** behind `launch_dir_dev`, for abstract `W, Wf` with the numeric inputs
that `#1756` (`box_model_le`, `box_model_fderiv_le`) and the frozen model supply. -/
theorem dir_core {a cT R KQ K₀ K₁ : ℝ} (ha : 0 < a) (hcT : 0 < cT) (hR : 0 ≤ R)
    (hKQ0 : 0 ≤ KQ) (hK₀0 : 0 ≤ K₀) (hK₁0 : 0 ≤ K₁) :
    ∃ C, 0 ≤ C ∧ ∀ (W Wf : E3 → E3) (Δ : E3) (t : ℝ), 0 < t → a * t ≤ 1 →
      t * (K₀ * R) ≤ cT / 2 → Δ ≠ 0 → cT * ‖Δ‖ ≤ ‖tan Δ‖ → ‖Δ‖ ≤ R →
      tan (Wf Δ) = tan Δ → ‖Wf Δ‖ ≤ (1 + KQ * R) * ‖Δ‖ → ‖fderiv ℝ Wf Δ‖ ≤ 1 + 2 * KQ * R →
      ‖W Δ - Wf Δ‖ ≤ t * K₀ * ‖Δ‖ ^ 2 → ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ ≤ t * K₁ * ‖Δ‖ →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ C * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤ C * t ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ')) Δ‖ ≤ C / ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (Wf Δ')) Δ‖ ≤ C / ‖Δ‖ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (W Δ')) Δ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (Wf Δ')) Δ := by
  obtain ⟨N₁, N₂, hN₁, hN₂, hpt⟩ := nrm_dev_pt ((1 + KQ * R) / cT)
  exact ⟨_, dcC_nonneg ha hcT hR hKQ0 hK₀0 hK₁0 hN₁ hN₂,
    dir_core_of ha hcT hR hKQ0 hK₀0 hK₁0 hN₁ hN₂ hpt⟩

/-- The constant of `launch_dir_dev_of`: `dcC` at `K_Q = 2M₂/a`, `K₀ = 2M₂ + M₃R/(2a)`,
`K₁ = 4M₂ + M₃R/a`. -/
def ldC (a M₂ M₃ cT R N₁ N₂ : ℝ) : ℝ :=
  dcC a cT R (2 * M₂ / a) (2 * M₂ + M₃ / (2 * a) * R) (4 * M₂ + M₃ / a * R) N₁ N₂

/-- `launch_dir_dev` with the explicit constant `dcC … N₁ N₂` for ANY normalization constants
`N₁, N₂` valid on the cone of `nrm_dev_pt_of` (used by `launch_dir_dev_slope`). -/
theorem launch_dir_dev_of {a M₂ M₃ cT R N₁ N₂ : ℝ} (ha : 0 < a) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hcT : 0 < cT) (hR : 0 ≤ R)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hpt : ∀ (W Wf : E3 → E3) (Δ : E3),
      tan (Wf Δ) = tan Δ → tan Δ ≠ 0 →
      ‖Wf Δ‖ ≤ (1 + 2 * M₂ / a * R) / cT * ‖tan Δ‖ → ‖W Δ - Wf Δ‖ ≤ ‖tan Δ‖ / 2 →
      DifferentiableAt ℝ W Δ → DifferentiableAt ℝ Wf Δ →
      ‖nrm (W Δ) - nrm (Wf Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖ * ‖W Δ - Wf Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (W Δ') - nrm (Wf Δ')) Δ‖ ≤
        2 * N₁ / ‖tan Δ‖ * ‖fderiv ℝ W Δ - fderiv ℝ Wf Δ‖ +
          4 * N₂ / ‖tan Δ‖ ^ 2 * ‖W Δ - Wf Δ‖ * ‖fderiv ℝ Wf Δ‖ ∧
      ‖fderiv ℝ nrm (W Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖ ∧ ‖fderiv ℝ nrm (Wf Δ)‖ ≤ 2 * N₁ / ‖tan Δ‖) :
    ∀ (ψ : E3 × E3 → E3) (z Δ : E3) (t : ℝ), 0 < t → a * t ≤ 1 →
      t * ((2 * M₂ + M₃ / (2 * a) * R) * R) ≤ cT / 2 →
      ψ (z, z) = 0 → (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) →
      ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))) →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) →
      Δ ≠ 0 → cT * ‖Δ‖ ≤ ‖tan Δ‖ → ‖Δ‖ ≤ R →
      ‖nrm (boxW ψ z a t Δ) - nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)‖ ≤
        ldC a M₂ M₃ cT R N₁ N₂ * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ') -
          nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤
        ldC a M₂ M₃ cT R N₁ N₂ * t ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ')) Δ‖ ≤ ldC a M₂ M₃ cT R N₁ N₂ / ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤
        ldC a M₂ M₃ cT R N₁ N₂ / ‖Δ‖ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (boxW ψ z a t Δ')) Δ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ := by
  have hKQ0 : 0 ≤ 2 * M₂ / a := by positivity
  have hcore := dir_core_of (KQ := 2 * M₂ / a) (K₀ := 2 * M₂ + M₃ / (2 * a) * R)
    (K₁ := 4 * M₂ + M₃ / a * R) ha hcT hR hKQ0 (by positivity) (by positivity) hN₁ hN₂ hpt
  intro ψ z Δ t ht hat hsmall hψ0 hψ1 hM₂ hψ hM₃ hΔ0 hsteep hΔR
  set d := ‖Δ‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 hΔ0
  have hown := own_coef_le ha hM₂
  have hWf2 : ‖frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ‖ ≤ (1 + 2 * M₂ / a * R) * d := by
    calc _ ≤ d + (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * d ^ 2 :=
          norm_frzW_le _ _ _ _
      _ ≤ d + 2 * M₂ / a * (R * d) := by
          gcongr; rw [pow_two]; exact mul_le_mul_of_nonneg_right hΔR hd0.le
      _ = _ := by ring
  have hDWf : ‖fderiv ℝ (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)) Δ‖ ≤
      1 + 2 * (2 * M₂ / a) * R := by
    calc _ ≤ 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * d :=
          norm_fderiv_frzW_le _ _ _ _
      _ ≤ _ := by gcongr
  have hε : ‖boxW ψ z a t Δ - frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ‖ ≤
      t * (2 * M₂ + M₃ / (2 * a) * R) * d ^ 2 := by
    calc _ ≤ t * (2 * M₂ * d ^ 2 + M₃ / (2 * a) * d ^ 3) :=
          box_model_le ha ht hat hψ0 hψ1 hM₂ hψ hM₃
      _ ≤ t * (2 * M₂ * d ^ 2 + M₃ / (2 * a) * (R * d ^ 2)) := by
          gcongr; rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hΔR (by positivity)
      _ = _ := by ring
  have hpair : ((z, z) : E3 × E3) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have hdψ : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) := by
    have := hψ 1 ⟨zero_le_one, le_rfl⟩
    rw [hpair] at this
    exact this.differentiableAt (by norm_num)
  have hε' : ‖fderiv ℝ (boxW ψ z a t) Δ -
      fderiv ℝ (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)) Δ‖ ≤
      t * (4 * M₂ + M₃ / a * R) * d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hb := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ h
    rw [sub_apply, fderiv_boxW_apply hdψ, (hasFDerivAt_frzW _ _ _ Δ).fderiv]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    calc _ ≤ t * (4 * M₂ * d + M₃ / a * d ^ 2) * ‖h‖ := hb
      _ ≤ t * (4 * M₂ * d + M₃ / a * (R * d)) * ‖h‖ := by
          gcongr; rw [pow_two]; exact mul_le_mul_of_nonneg_right hΔR hd0.le
      _ = _ := by ring
  exact hcore _ _ Δ t ht hat hsmall hΔ0 hsteep hΔR (tan_frzW _ _ _ Δ) hWf2 hDWf hε hε'
    (hasFDerivAt_boxW hdψ).differentiableAt (hasFDerivAt_frzW _ _ _ Δ).differentiableAt

/-- **W5b-4 (A′): true vs frozen launch direction, box units.** Under the steep cut-off
`c_T ‖Δ‖ ≤ ‖Δ'‖` (`SteepCut`), `0 < ‖Δ‖ ≤ R`, the box scale `s = (a t², t, t)` with `a t ≤ 1`
and the smallness `t K₀ R ≤ c_T / 2` (`K₀ = 2 M₂ + M₃ R / (2a)`), the normalized launch vectors
`N(V) = V / ‖V'‖` of the true (`boxW`) and own-bend frozen (`frzW`) inverse launch maps satisfy
`‖N(W Δ) − N(Wf Δ)‖ ≤ C t ‖Δ‖` and `‖D_Δ (N ∘ W − N ∘ Wf)‖ ≤ C t`, with `C` uniform in `ψ`,
`z`, `Δ`, `t`. `N`'s `e₀` entry is the launch slope `λ_box = V₀/‖V'‖` (the physical launch
normal speed is `a t λ_box`) and its tangential part the unit launch direction `ω`. -/
theorem launch_dir_dev {a M₂ M₃ cT R : ℝ} (ha : 0 < a) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hcT : 0 < cT) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ (ψ : E3 × E3 → E3) (z Δ : E3) (t : ℝ), 0 < t → a * t ≤ 1 →
      t * ((2 * M₂ + M₃ / (2 * a) * R) * R) ≤ cT / 2 →
      ψ (z, z) = 0 → (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) →
      ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))) →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) →
      Δ ≠ 0 → cT * ‖Δ‖ ≤ ‖tan Δ‖ → ‖Δ‖ ≤ R →
      ‖nrm (boxW ψ z a t Δ) - nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)‖ ≤
        C * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ') -
          nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤ C * t ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ')) Δ‖ ≤ C / ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤
        C / ‖Δ‖ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (boxW ψ z a t Δ')) Δ ∧
      DifferentiableAt ℝ (fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ := by
  obtain ⟨N₁, N₂, hN₁, hN₂, hpt⟩ := nrm_dev_pt ((1 + 2 * M₂ / a * R) / cT)
  exact ⟨_, dcC_nonneg ha hcT hR (by positivity) (by positivity) (by positivity) hN₁ hN₂,
    launch_dir_dev_of ha hM₂0 hM₃0 hcT hR hN₁ hN₂ hpt⟩

/-! ## Part 3b: `SteepCut` from a cap on the true launch slope

`#1730`'s cut `ζ(x λ²/(4κ))` and the curve box `|Λ| < Λ₀ + 1` both bound the **true** launch slope
`λ = (boxW Δ)₀ / ‖tan (boxW Δ)‖`, not `‖Δ‖ / ‖Δ'‖`. A cap `|λ| ≤ L` gives `SteepCut` with
`c_T = 1/(2(1 + L + K_Q R))`, once `(1 + L) t K₀ R ≤ 1/2`. The cap `L` is NOT uniform in the box
height on `ζ`'s support (`L² ≈ 3κ/x`), so `c_T` degrades with `L` (STATUS_W5B4.md, 22:40Z). -/

theorem bendQ_tan (a₁ a₂ b : ℝ) (Δ : E3) : bendQ a₁ a₂ b (tan Δ) = bendQ a₁ a₂ b Δ := by
  simp [bendQ, tan, e0_apply]

/-- **`SteepCut` from a slope cap.** With the `#1756` hypotheses on `ψ`, `‖Δ‖ ≤ R`, the true box
launch slope capped, `|V₀| ≤ L ‖tan V‖` (`V = boxW Δ`), and `(1 + L) t K₀ R ≤ 1/2`:
`‖Δ‖ ≤ 2 (1 + L + (2M₂/a) R) ‖tan Δ‖`. -/
theorem steepCut_of_slope {a M₂ M₃ R L : ℝ} (ha : 0 < a) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hR : 0 ≤ R) (hL : 0 ≤ L) {ψ : E3 × E3 → E3} {z Δ : E3} {t : ℝ} (ht : 0 < t)
    (hat : a * t ≤ 1) (hψ0 : ψ (z, z) = 0) (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (hΔR : ‖Δ‖ ≤ R)
    (hsmall : (1 + L) * (t * ((2 * M₂ + M₃ / (2 * a) * R) * R)) ≤ 1 / 2)
    (hslope : |boxW ψ z a t Δ 0| ≤ L * ‖tan (boxW ψ z a t Δ)‖) :
    ‖Δ‖ ≤ 2 * (1 + L + 2 * M₂ / a * R) * ‖tan Δ‖ := by
  set V := boxW ψ z a t Δ with hV
  set Vf := frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ with hVf
  set d := ‖Δ‖ with hd
  set r := ‖tan Δ‖ with hr
  set K₀ := 2 * M₂ + M₃ / (2 * a) * R with hK₀
  set k := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z| with hk
  have hd0 : 0 ≤ d := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hkle : k ≤ 2 * M₂ / a := own_coef_le ha hM₂
  have hk0 : 0 ≤ k := by positivity
  have hrd : r ≤ d := norm_tan_le Δ
  -- the model error
  have hε : ‖V - Vf‖ ≤ t * K₀ * R * d := by
    calc ‖V - Vf‖ ≤ t * (2 * M₂ * d ^ 2 + M₃ / (2 * a) * d ^ 3) :=
          box_model_le ha ht hat hψ0 hψ1 hM₂ hψ hM₃
      _ ≤ t * (2 * M₂ * (R * d) + M₃ / (2 * a) * (R * (R * d))) := by
          have h2 : d ^ 2 ≤ R * d := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΔR hd0
          have h3 : d ^ 3 ≤ R * (R * d) := by
            rw [pow_succ, mul_comm]; exact mul_le_mul hΔR h2 (by positivity) hR
          gcongr
      _ = t * K₀ * R * d := by rw [hK₀]; ring
  set ε := ‖V - Vf‖ with hεdef
  -- components
  have hΔsplit : Δ = Δ 0 • e0 + tan Δ := by rw [tan]; abel
  have hΔle : d ≤ |Δ 0| + r := by
    calc d = ‖Δ 0 • e0 + tan Δ‖ := by rw [← hΔsplit]
      _ ≤ ‖Δ 0 • e0‖ + r := norm_add_le _ _
      _ = |Δ 0| + r := by rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  have hΔ0 : Δ 0 = Vf 0 + bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ := by
    simp [hVf, frzW, frozenPsi, e0_apply]
  have hbend : |bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ| ≤ k * R * r := by
    rw [← bendQ_tan]
    calc _ ≤ k * r ^ 2 := abs_bendQ_le _ _ _ _
      _ ≤ k * (R * r) := by
          gcongr; rw [pow_two]; exact mul_le_mul_of_nonneg_right (hrd.trans hΔR) hr0
      _ = k * R * r := by ring
  have hVf0 : |Vf 0| ≤ |V 0| + ε := by
    have h1 : |(V - Vf) 0| ≤ ε := abs_apply_le _ 0
    have h2 : (V - Vf) 0 = V 0 - Vf 0 := by simp
    rw [h2] at h1
    have := abs_sub_abs_le_abs_sub (Vf 0) (V 0)
    rw [abs_sub_comm] at this
    linarith
  have htanV : ‖tan V‖ ≤ r + ε := by
    have e : tan V = tan Vf + tan (V - Vf) := by rw [tan_sub]; abel
    calc ‖tan V‖ = ‖tan Vf + tan (V - Vf)‖ := by rw [e]
      _ ≤ ‖tan Vf‖ + ‖tan (V - Vf)‖ := norm_add_le _ _
      _ ≤ r + ε := by rw [hVf, tan_frzW]; gcongr; exact norm_tan_le _
  have hV0 : |V 0| ≤ L * (r + ε) := hslope.trans (mul_le_mul_of_nonneg_left htanV hL)
  have hΔ0le : |Δ 0| ≤ L * (r + ε) + ε + k * R * r := by
    rw [hΔ0]
    calc _ ≤ |Vf 0| + |bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hεd : (1 + L) * ε ≤ d / 2 := by
    calc (1 + L) * ε ≤ (1 + L) * (t * K₀ * R * d) := by gcongr
      _ = (1 + L) * (t * (K₀ * R)) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hsmall hd0
      _ = d / 2 := by ring
  have hkR : k * R ≤ 2 * M₂ / a * R := mul_le_mul_of_nonneg_right hkle hR
  nlinarith [mul_le_mul_of_nonneg_right hkR hr0]

/-! ## Part 3c: the deviation with polynomial-in-slope constants (W5b-4 option 1)

`ζ` of `#1730` is the only cut-off, so the true box launch slope `L` is not bounded uniformly.
Feeding `steepCut_of_slope` (`c_T = 1/(2Λ)`, `Λ = 1 + L + K_Q R`) and the linear-in-slope
normalization bounds (`nrm_fderiv_bounds_lin`) through `launch_dir_dev_of`, every constant is
`C₀ (1 + L)³` with `C₀` independent of `L`, `ψ`, `z`, `Δ`, `t`. Since
`(1 + L)³ ≤ 4 (1 + L²)²`, the weight deviation grows at most like `(1 + L²)²` in the box slope,
which the Gaussian of the weight absorbs (`k = 2` in `#1764`'s `ε (1 + λ²)^k`). -/

/-- **W5b-4 (A′) with polynomial-in-slope constants.** With `#1756`'s hypotheses on `ψ`,
`0 < ‖Δ‖ ≤ R`, the true box launch slope capped, `|V₀| ≤ L ‖tan V‖` (`V = boxW Δ`), and the
smallness `4 (1 + L + K_Q R) t K₀ R ≤ 1`: the four (A′) bounds hold with the constant
`C₀ (1 + L)³`, `C₀` depending only on `a, M₂, M₃, R`. No `SteepCut` hypothesis. -/
theorem launch_dir_dev_slope {a M₂ M₃ R : ℝ} (ha : 0 < a) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hR : 0 ≤ R) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (L : ℝ) (ψ : E3 × E3 → E3) (z Δ : E3) (t : ℝ), 0 ≤ L → 0 < t →
      a * t ≤ 1 →
      4 * (1 + L + 2 * M₂ / a * R) * (t * ((2 * M₂ + M₃ / (2 * a) * R) * R)) ≤ 1 →
      ψ (z, z) = 0 → (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) →
      ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))) →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) →
      Δ ≠ 0 → ‖Δ‖ ≤ R → |boxW ψ z a t Δ 0| ≤ L * ‖tan (boxW ψ z a t Δ)‖ →
      ‖nrm (boxW ψ z a t Δ) - nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)‖ ≤
        C₀ * (1 + L) ^ 3 * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ') -
          nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤ C₀ * (1 + L) ^ 3 * t ∧
      ‖fderiv ℝ (fun Δ' => nrm (boxW ψ z a t Δ')) Δ‖ ≤ C₀ * (1 + L) ^ 3 / ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')) Δ‖ ≤
        C₀ * (1 + L) ^ 3 / ‖Δ‖ := by
  obtain ⟨m₁, m₂, hm₁, hm₂, hb⟩ := nrm_fderiv_bounds_lin
  set q := 2 * M₂ / a * R with hq
  set K₀ := 2 * M₂ + M₃ / (2 * a) * R with hK₀
  set K₁ := 4 * M₂ + M₃ / a * R with hK₁
  have hq0 : 0 ≤ q := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  set X := K₀ + K₁ + (1 + 2 * q + K₁ * R / a) with hX
  have hX0 : 0 ≤ X := by positivity
  set D := 20 * m₁ * (1 + q) * X + 80 * m₂ * (1 + q) * K₀ * (1 + 2 * q) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * (1 + q) ^ 3, by positivity, ?_⟩
  intro L ψ z Δ t hL ht hat hsm hψ0 hψ1 hM₂ hψ hM₃ hΔ0 hΔR hslope
  set Λ := 1 + L + q with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set cT := (2 * Λ)⁻¹ with hcT
  have hcT0 : 0 < cT := by positivity
  set Bf := (1 + 2 * M₂ / a * R) / cT with hBf
  have hBf' : Bf = 2 * Λ * (1 + q) := by rw [hBf, hcT, div_inv_eq_mul]; ring
  have hBf0 : 0 ≤ Bf := by rw [hBf']; positivity
  have hB1 : 1 ≤ 2 * Bf + 1 := by linarith
  have hpt := nrm_dev_pt_of (Bf := Bf) (M₁ := m₁ * (2 * Bf + 1)) (M₂ := m₂ * (2 * Bf + 1))
    (by positivity) (by positivity) (fun V hV hVB => hb (2 * Bf + 1) hB1 V hV hVB)
  have hx0 : 0 ≤ t * (K₀ * R) := by positivity
  have hsm' : (1 + L) * (t * (K₀ * R)) ≤ 1 / 2 := by
    have : (1 + L) * (t * (K₀ * R)) ≤ Λ * (t * (K₀ * R)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  have hsteep0 := steepCut_of_slope ha hM₂0 hM₃0 hR hL ht hat hψ0 hψ1 hM₂ hψ hM₃ hΔR hsm' hslope
  have hsteep : cT * ‖Δ‖ ≤ ‖tan Δ‖ := by
    rw [hcT, inv_mul_le_iff₀ (by positivity)]; exact hsteep0
  have hsmall : t * (K₀ * R) ≤ cT / 2 := by
    rw [hcT, show (2 * Λ)⁻¹ / 2 = 1 / (4 * Λ) by field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨v1, v2, v3, v4, -, -⟩ := launch_dir_dev_of ha hM₂0 hM₃0 hcT0 hR (by positivity)
    (by positivity) hpt ψ z Δ t ht hat hsmall hψ0 hψ1 hM₂ hψ hM₃ hΔ0 hsteep hΔR
  -- the constant
  have hN : 2 * Bf + 1 ≤ 5 * (1 + q) * Λ := by
    have : 1 ≤ (1 + q) * Λ := one_le_mul_of_one_le_of_one_le (by linarith) hΛ1
    rw [hBf']; linarith
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hΛL : Λ ≤ (1 + L) * (1 + q) := by
    have e : (1 + L) * (1 + q) = Λ + L * q := by rw [hΛ]; ring
    rw [e]; linarith [mul_nonneg hL hq0]
  have hC : ldC a M₂ M₃ cT R (m₁ * (2 * Bf + 1)) (m₂ * (2 * Bf + 1)) ≤
      D * (1 + q) ^ 3 * (1 + L) ^ 3 := by
    have e : ldC a M₂ M₃ cT R (m₁ * (2 * Bf + 1)) (m₂ * (2 * Bf + 1)) =
        4 * Λ * (m₁ * (2 * Bf + 1)) * X + 16 * Λ ^ 2 * (m₂ * (2 * Bf + 1)) * K₀ * (1 + 2 * q) := by
      simp only [ldC, dcC, hcT, div_inv_eq_mul, inv_pow, hX, hq, hK₀, hK₁]
      ring
    rw [e]
    calc _ ≤ 4 * Λ * (m₁ * (5 * (1 + q) * Λ)) * X +
          16 * Λ ^ 2 * (m₂ * (5 * (1 + q) * Λ)) * K₀ * (1 + 2 * q) := by gcongr
      _ = Λ ^ 2 * (20 * m₁ * (1 + q) * X) + Λ ^ 3 * (80 * m₂ * (1 + q) * K₀ * (1 + 2 * q)) := by
          ring
      _ ≤ Λ ^ 3 * (20 * m₁ * (1 + q) * X) + Λ ^ 3 * (80 * m₂ * (1 + q) * K₀ * (1 + 2 * q)) := by
          gcongr
      _ = D * Λ ^ 3 := by rw [hD]; ring
      _ ≤ D * ((1 + L) * (1 + q)) ^ 3 := by gcongr
      _ = _ := by ring
  have hd0 : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ0
  refine ⟨v1.trans ?_, v2.trans ?_, v3.trans ?_, v4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht.le) hd0.le
  · exact mul_le_mul_of_nonneg_right hC ht.le
  · exact div_le_div_of_nonneg_right hC hd0.le
  · exact div_le_div_of_nonneg_right hC hd0.le

/-- `(1 + L)³ ≤ 4 (1 + L²)²`: the `k = 2` growth factor handed to `#1764`. -/
theorem one_add_pow_three_le (L : ℝ) : (1 + L) ^ 3 ≤ 4 * (1 + L ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (L - 1), sq_nonneg L, sq_nonneg (L + 1), sq_nonneg (L ^ 2 - 1),
    sq_nonneg (L ^ 2 + L)]

/-! ## Part 4: wiring into `curve_bridge_pts` (W3b's sheet weights) -/

section wiring

open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.SUVCurveWeights3D
open MathlibExt.Analysis.Scattering.SUVLaunchPullback3D

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : Coord Q → ℝ → ℝ} {Uq : Set Q} {r₀ t₁ κ Λ₀ : ℝ} {Wt : Coord Q → ℝ → F}

-- `E3 →L E3 →L Coord Q` (the second derivative of the chart) needs one more level of pending
-- synthesis.
set_option maxSynthPendingDepth 3 in
/-- **W5b-4c: the sheet weight bridge.** The true and own-bend frozen sheets, read in rescaled
curve coordinates through any chart `χ : E3 → Coord Q` of the normalized launch vector
(`p = χ ∘ N ∘ boxW`, `pf = χ ∘ N ∘ frzW`; `χ` may depend on the own point and on `s, t`, e.g.
`χ V = (x(z)/δ, q(z, V'), a t V₀ / s)`), give `δw = a_δ(p) − a_δ(pf)` with
`‖δw‖ ≤ C t ‖Δ‖` and `‖D_Δ δw‖ ≤ C t`. Hypotheses on `χ`: on a convex `Sχ` holding both
normalized vectors, `‖Dχ‖ ≤ Aχ`, `‖D²χ‖ ≤ Bχ`, with `s Aχ, s Aχ², s Bχ ≤ Ā` (for
`χ`'s `Λ`-row `a t / s` this is `a t ≤ 1` and `t ≤ s²`); both chart points in `Kc`. The `SteepCut`
`c_T ‖Δ‖ ≤ ‖Δ'‖` and the `#1756` hypotheses on `ψ` are those of `launch_dir_dev`. -/
theorem sheet_weight_bridge [CompleteSpace Q] (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀)
    (hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => Wt z.1 z.2)) (w₀ : F) (hW0 : ∀ p, Wt p 0 = w₀)
    {Kc : Set (Coord Q)} (hKc : IsCompact Kc) (hKcv : Convex ℝ Kc)
    (hKcB : Kc ⊆ curveBox Uq Λ₀) {s₀ : ℝ} (hs₀ : s₀ < sC r₀ t₁ κ Λ₀)
    {a M₂ M₃ cT R Ā : ℝ} (ha : 0 < a) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃) (hcT : 0 < cT)
    (hR : 0 ≤ R) (hĀ : 0 ≤ Ā) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 s₀, ∀ (ψ : E3 × E3 → E3) (z Δ : E3) (t : ℝ)
      (χ : E3 → Coord Q) (Sχ : Set E3) (Aχ Bχ : ℝ), 0 < t → a * t ≤ 1 →
      t * ((2 * M₂ + M₃ / (2 * a) * R) * R) ≤ cT / 2 →
      ψ (z, z) = 0 → (∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v) →
      ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))) →
      (∀ r ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) →
      Δ ≠ 0 → cT * ‖Δ‖ ≤ ‖tan Δ‖ → ‖Δ‖ ≤ R →
      Convex ℝ Sχ → nrm (boxW ψ z a t Δ) ∈ Sχ →
      nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ) ∈ Sχ →
      (∀ P ∈ Sχ, DifferentiableAt ℝ χ P) → (∀ P ∈ Sχ, DifferentiableAt ℝ (fderiv ℝ χ) P) →
      (∀ P ∈ Sχ, ‖fderiv ℝ χ P‖ ≤ Aχ) → (∀ P ∈ Sχ, ‖fderiv ℝ (fderiv ℝ χ) P‖ ≤ Bχ) →
      s * Aχ ≤ Ā → s * Aχ ^ 2 ≤ Ā → s * Bχ ≤ Ā →
      χ (nrm (boxW ψ z a t Δ)) ∈ Kc →
      χ (nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)) ∈ Kc →
      ‖(Wt (scaleS s (χ (nrm (boxW ψ z a t Δ))))
            (exitTime α (s ^ 2) (scaleS s (χ (nrm (boxW ψ z a t Δ))))) - w₀) -
        (Wt (scaleS s (χ (nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ))))
            (exitTime α (s ^ 2)
              (scaleS s (χ (nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ))))) - w₀)‖ ≤
        C * t * ‖Δ‖ ∧
      ‖fderiv ℝ (fun Δ' =>
          (Wt (scaleS s (χ (nrm (boxW ψ z a t Δ'))))
            (exitTime α (s ^ 2) (scaleS s (χ (nrm (boxW ψ z a t Δ'))))) - w₀) -
          (Wt (scaleS s (χ (nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ'))))
            (exitTime α (s ^ 2)
              (scaleS s (χ (nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ'))))) - w₀))
          Δ‖ ≤ C * t := by
  obtain ⟨Cb, hCb, hb⟩ := curve_bridge_pts (E' := E3) h hΛ hW w₀ hW0 hKc hKcv hKcB hs₀
  obtain ⟨Cl, hCl, hl⟩ := launch_dir_dev ha hM₂0 hM₃0 hcT hR
  refine ⟨Cb * Ā * (Cl + 2 * Cl ^ 2), by positivity, ?_⟩
  intro s hs ψ z Δ t χ Sχ Aχ Bχ ht hat hsmall hψ0 hψ1 hM₂ hψ hM₃ hΔ0 hsteep hΔR hSc hS1 hS2
    hχd hχdd hAχ hBχ hĀ1 hĀ2 hĀ3 hK1 hK2
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hl ψ z Δ t ht hat hsmall hψ0 hψ1 hM₂ hψ hM₃ hΔ0 hsteep hΔR
  set nW := fun Δ' => nrm (boxW ψ z a t Δ')
  set nWf := fun Δ' => nrm (frzW (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ')
  have hs0 : 0 < s := hs.1
  have hd0 : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ0
  have hAχ0 : 0 ≤ Aχ := (norm_nonneg _).trans (hAχ _ hS1)
  have hBχ0 : 0 ≤ Bχ := (norm_nonneg _).trans (hBχ _ hS1)
  obtain ⟨c1, c2⟩ := comp_dev_le (W := nW) (Wf := nWf) (u := Δ) hSc hS1 hS2 hχd hχdd hAχ hBχ l5 l6
  have hdp : DifferentiableAt ℝ (fun Δ' => χ (nW Δ')) Δ := (hχd _ hS1).comp Δ l5
  have hdpf : DifferentiableAt ℝ (fun Δ' => χ (nWf Δ')) Δ := (hχd _ hS2).comp Δ l6
  obtain ⟨b1, b2⟩ := hb s hs (fun Δ' => χ (nW Δ')) (fun Δ' => χ (nWf Δ')) Δ hK1 hK2 hdp hdpf
  -- the chart-point distance and derivatives
  have hp : ‖χ (nW Δ) - χ (nWf Δ)‖ ≤ Aχ * (Cl * t * ‖Δ‖) :=
    c1.trans (mul_le_mul_of_nonneg_left l1 hAχ0)
  have hDp : ‖fderiv ℝ (fun Δ' => χ (nW Δ')) Δ‖ ≤ Aχ * (Cl / ‖Δ‖) := by
    have hc : HasFDerivAt (fun Δ' => χ (nW Δ')) ((fderiv ℝ χ (nW Δ)).comp (fderiv ℝ nW Δ)) Δ :=
      (hχd _ hS1).hasFDerivAt.comp Δ l5.hasFDerivAt
    rw [hc.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hAχ _ hS1) l3 (norm_nonneg _) hAχ0)
  have hDd : ‖fderiv ℝ (fun Δ' => χ (nW Δ')) Δ - fderiv ℝ (fun Δ' => χ (nWf Δ')) Δ‖ ≤
      Aχ * (Cl * t) + Bχ * (Cl * t * ‖Δ‖) * (Cl / ‖Δ‖) := by
    have hsub : fderiv ℝ (fun Δ' => χ (nW Δ')) Δ - fderiv ℝ (fun Δ' => χ (nWf Δ')) Δ =
        fderiv ℝ (fun u' => χ (nW u') - χ (nWf u')) Δ := (fderiv_sub hdp hdpf).symm
    rw [hsub]
    refine c2.trans ?_
    gcongr
    calc ‖fderiv ℝ nW Δ - fderiv ℝ nWf Δ‖ = ‖fderiv ℝ (fun u' => nW u' - nWf u') Δ‖ := by
          rw [show (fun u' => nW u' - nWf u') = nW - nWf from rfl, fderiv_sub l5 l6]
      _ ≤ Cl * t := l2
  refine ⟨?_, ?_⟩
  · calc _ ≤ Cb * s * ‖χ (nW Δ) - χ (nWf Δ)‖ := b1
      _ ≤ Cb * s * (Aχ * (Cl * t * ‖Δ‖)) := by gcongr
      _ = Cb * (s * Aχ) * Cl * t * ‖Δ‖ := by ring
      _ ≤ Cb * Ā * Cl * t * ‖Δ‖ := by gcongr
      _ ≤ Cb * Ā * (Cl + 2 * Cl ^ 2) * t * ‖Δ‖ := by
          gcongr; nlinarith [sq_nonneg Cl]
  · calc _ ≤ Cb * s * (‖χ (nW Δ) - χ (nWf Δ)‖ * ‖fderiv ℝ (fun Δ' => χ (nW Δ')) Δ‖ +
          ‖fderiv ℝ (fun Δ' => χ (nW Δ')) Δ - fderiv ℝ (fun Δ' => χ (nWf Δ')) Δ‖) := b2
      _ ≤ Cb * s * (Aχ * (Cl * t * ‖Δ‖) * (Aχ * (Cl / ‖Δ‖)) +
          (Aχ * (Cl * t) + Bχ * (Cl * t * ‖Δ‖) * (Cl / ‖Δ‖))) := by gcongr
      _ = Cb * ((s * Aχ ^ 2) * Cl ^ 2 + (s * Aχ) * Cl + (s * Bχ) * Cl ^ 2) * t := by
          field_simp
          ring
      _ ≤ Cb * (Ā * Cl ^ 2 + Ā * Cl + Ā * Cl ^ 2) * t := by gcongr
      _ = Cb * Ā * (Cl + 2 * Cl ^ 2) * t := by ring

end wiring

end MathlibExt.Analysis.Scattering.LaunchDirectionDev3D
