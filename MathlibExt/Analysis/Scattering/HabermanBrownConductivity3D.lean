/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

/-!
# Haberman `W^{1,3}` Calderón (AH93), data link D1: Brown's identity in conductivity form

For `g_i = c₀ + g₀ᵢ` (`γ_i = g_i²`, `a_i = ∇g₀ᵢ / g_i`) and Schrödinger solutions `v_i`, write
`D_i = ∇v_i - v_i a_i`, so that `u_i = g_i⁻¹ v_i` has `∇u_i = g_i⁻¹ D_i` and
`γ_i ∇u_i = g_i D_i`. This file proves, Mathlib-only:

* `habWeakSolR_conductivity`: the conductivity equation `∫ γ ⟪∇u, ∇ψ⟫ = ∫ g ⟪D, ∇ψ⟫ = 0`
  for bounded compactly supported `ψ` with `∇ψ ∈ L²` (the test `θ = g ψ` of P3b).
* `hasWeakGrad_ratio_mul`: `∇((g₁/g₂) v) = (g₁/g₂)(∇v - v a₂ + v a₁)` weakly.
* `habBrownGap_eq_conductivity` (**Brown's identity, conductivity form**): if `g₀₁ = g₀₂`
  outside an open `U ⊇ supp a₁ ∪ supp a₂` on which a smooth compactly supported cutoff is `1`,
  then `⟨q₁ - q₂, v₁v₂⟩ = ∫ (g₁/g₂ - g₂/g₁) ⟪D₁, D₂⟫`. Pointwise the integrand is
  `(γ₁ - γ₂) ⟪∇u₁, ∇u₂⟫`, the box Alessandrini integrand of AH64 (data link D2).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the conductivity data and `L²_loc` helpers -/

section Setup

/-- Conductivity data: `g = c₀ + g₀` with `g₀, ∇g₀ ∈ L²`, `c ≤ g ≤ C` (`c > 0`), and
`a = ∇g₀ / g` (so `γ = g²`, `a = ∇ log γ^{1/2}`). -/
structure HabCond (c₀ c C : ℝ) (g₀ : R3 → ℝ) (dg₀ : R3 → R3) (a : R3 → R3) : Prop where
  c0 : c₀ ≠ 0
  pos : 0 < c
  mem : MemLp g₀ 2 volume
  dmem : MemLp dg₀ 2 volume
  wg : HasWeakGrad g₀ dg₀
  low : ∀ x, c ≤ c₀ + g₀ x
  up : ∀ x, c₀ + g₀ x ≤ C
  ha : ∀ x, a x = (c₀ + g₀ x)⁻¹ • dg₀ x

theorem HabCond.pos_at {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ a : R3 → R3}
    (h : HabCond c₀ c C g₀ dg₀ a) (x : R3) : 0 < c₀ + g₀ x := h.pos.trans_le (h.low x)

theorem HabCond.dg_eq {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ a : R3 → R3}
    (h : HabCond c₀ c C g₀ dg₀ a) (x : R3) : dg₀ x = (c₀ + g₀ x) • a x := by
  rw [h.ha x, smul_inv_smul₀ (h.pos_at x).ne']

theorem HabCond.abs_le {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ a : R3 → R3}
    (h : HabCond c₀ c C g₀ dg₀ a) (x : R3) : |c₀ + g₀ x| ≤ C := by
  rw [abs_of_pos (h.pos_at x)]; exact h.up x

theorem HabCond.aesm {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ a : R3 → R3}
    (h : HabCond c₀ c C g₀ dg₀ a) : AEStronglyMeasurable (fun x => c₀ + g₀ x) volume :=
  aestronglyMeasurable_const.add h.mem.aestronglyMeasurable

/-- A bounded measurable multiplier keeps `L²_loc`. -/
theorem MemL2Loc.bdd_mul {f h : R3 → ℝ} (hf : MemL2Loc f) (hm : AEStronglyMeasurable h volume)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) : MemL2Loc fun x => h x * f x := by
  intro ψ hψ hψc
  refine (hf ψ hψ hψc).of_le_mul (c := B) ((hm.mul (hf ψ hψ hψc).aestronglyMeasurable).congr
    (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (Eventually.of_forall fun x => ?_)
  rw [show h x * f x * ψ x = h x * (f x * ψ x) by ring, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem MemL2LocV.bdd_smul {f : R3 → R3} {h : R3 → ℝ} (hf : MemL2LocV f)
    (hm : AEStronglyMeasurable h volume) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    MemL2LocV fun x => h x • f x := by
  intro ψ hψ hψc
  refine (hf ψ hψ hψc).of_le_mul (c := B) ((hm.smul (hf ψ hψ hψc).aestronglyMeasurable).congr
    (Eventually.of_forall fun x => by simp only [Pi.smul_apply', smul_smul, mul_comm]))
    (Eventually.of_forall fun x => ?_)
  rw [smul_smul, mul_comm, ← smul_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem MemL2LocV.add {f g : R3 → R3} (hf : MemL2LocV f) (hg : MemL2LocV g) :
    MemL2LocV fun x => f x + g x := fun ψ hψ hψc =>
  ((hf ψ hψ hψc).add (hg ψ hψ hψc)).ae_eq (Eventually.of_forall fun _ => (smul_add _ _ _).symm)

theorem MemL2LocV.sub {f g : R3 → R3} (hf : MemL2LocV f) (hg : MemL2LocV g) :
    MemL2LocV fun x => f x - g x := fun ψ hψ hψc =>
  ((hf ψ hψ hψc).sub (hg ψ hψ hψc)).ae_eq (Eventually.of_forall fun _ => (smul_sub _ _ _).symm)

/-- `L²_loc` functions are locally integrable. -/
theorem MemL2Loc.locallyIntegrable {f : R3 → ℝ} (hf : MemL2Loc f) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  have := (hf.integrable hχ hχc).integrableOn (s := K)
  exact this.congr_fun (fun x hx => by simp [hχK x hx]) hK.measurableSet

theorem MemL2LocV.locallyIntegrable {f : R3 → R3} (hf : MemL2LocV f) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  have : IsFiniteMeasure (volume.restrict (tsupport χ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hχc.measure_lt_top⟩
  have h1 : IntegrableOn (fun x => χ x • f x) (tsupport χ) volume :=
    ((hf χ hχ hχc).restrict (tsupport χ)).integrable (by norm_num)
  have h2 : Integrable (fun x => χ x • f x) volume := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  exact h2.integrableOn.congr_fun (fun x hx => by simp [hχK x hx]) hK.measurableSet

/-- A bounded measurable multiplier keeps `L¹_loc`. -/
theorem locallyIntegrable_bdd_mul {f h : R3 → ℝ} (hf : LocallyIntegrable f volume)
    (hm : AEStronglyMeasurable h volume) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    LocallyIntegrable (fun x => h x * f x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hf.integrableOn_isCompact hK).bdd_mul (c := B) hm.restrict
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

end Setup

/-! ## Section 2: the conductivity equation -/

section Conductivity

theorem cond_pointwise (dv dψ a : R3) (v ψ g : ℝ) :
    inner ℝ dv (g • dψ + ψ • (g • a)) +
      (‖a‖ ^ 2 * (v * (g * ψ)) - inner ℝ ((g * ψ) • dv + v • (g • dψ + ψ • (g • a))) a) =
    g * inner ℝ (dv - v • a) dψ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm dψ a]
  ring

/-- A bounded integrable function is in `L²`. -/
theorem memLp_two_of_bdd {ψ : R3 → ℝ} (hψi : Integrable ψ volume) {M : ℝ}
    (hM : ∀ x, |ψ x| ≤ M) : MemLp ψ 2 volume := by
  rw [memLp_two_iff_integrable_sq hψi.aestronglyMeasurable]
  refine (hψi.norm.const_mul M).mono' (hψi.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

/-- **The conductivity equation.** With `D = ∇v - v a` (so `γ ∇u = g D` for `u = g⁻¹ v`),
`∫ g ⟪D, ∇ψ⟫ = 0` for every bounded integrable compactly supported `ψ` with compactly supported
weak gradient in `L²`. -/
theorem habWeakSolR_conductivity {a : R3 → R3} {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolR a v dv) (hdv2 : MemL2LocV dv) (hva : MemL2LocV fun x => v x • a x)
    {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ : R3 → R3} (hG : HabCond c₀ c C g₀ dg₀ a)
    {ψ : R3 → ℝ} {dψ : R3 → R3} (hψi : Integrable ψ volume) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hψc : HasCompactSupport ψ) (hdψ : MemLp dψ 2 volume) (hdψc : HasCompactSupport dψ)
    (hw : HasWeakGrad ψ dψ) :
    ∫ x, (c₀ + g₀ x) * inner ℝ (dv x - v x • a x) (dψ x) = 0 := by
  have hψ2 := memLp_two_of_bdd hψi hM
  have hθw := hasWeakGrad_const_add_mul c₀ hG.mem hG.dmem hG.wg (MemLp.memL2Loc hψ2)
    (fun e => MemLp.memL2Loc (memLp_inner_const hdψ e)) hw
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hG.abs_le 0)
  have hθi : Integrable (fun x => (c₀ + g₀ x) * ψ x) volume :=
    hψi.bdd_mul (c := C) hG.aesm (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hG.abs_le x)
  have hθb : ∀ x, |(c₀ + g₀ x) * ψ x| ≤ C * M := fun x => by
    rw [abs_mul]; exact mul_le_mul (hG.abs_le x) (hM x) (abs_nonneg _) hC0
  have hdθ : MemLp (fun x => (c₀ + g₀ x) • dψ x + ψ x • dg₀ x) 2 volume := by
    refine MemLp.add ?_ ?_
    · exact hdψ.of_le_mul (c := C) (hG.aesm.smul hdψ.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hG.abs_le x) (norm_nonneg _))
    · exact hG.dmem.of_le_mul (c := M) (hψi.aestronglyMeasurable.smul
        hG.dmem.aestronglyMeasurable) (Eventually.of_forall fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hdθc : HasCompactSupport (fun x => (c₀ + g₀ x) • dψ x + ψ x • dg₀ x) :=
    (hdψc.smul_left (f := fun x => c₀ + g₀ x)).add (hψc.smul_right (f' := dg₀))
  have h := HabWeakSolR.apply_weak hs hdv2 hva hθi hθb hψc.mul_left hdθ hdθc hθw
  rw [← h]
  congr 1; funext x
  rw [hG.dg_eq x]
  exact (cond_pointwise _ _ _ _ _ _).symm

end Conductivity

/-! ## Section 3: the weak gradient of `(g₁/g₂) v` -/

section Ratio

theorem MemL2LocV.inner_const {f : R3 → R3} (hf : MemL2LocV f) (e : R3) :
    MemL2Loc fun x => inner ℝ (f x) e := fun ψ hψ hψc =>
  (memLp_inner_const (hf ψ hψ hψc) e).ae_eq (Eventually.of_forall fun x => by
    simp only [real_inner_smul_left]; ring)

theorem habCond_inv_abs_le {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ a : R3 → R3}
    (h : HabCond c₀ c C g₀ dg₀ a) (x : R3) : |(c₀ + g₀ x)⁻¹| ≤ c⁻¹ := by
  rw [abs_of_pos (inv_pos.2 (h.pos_at x))]; exact inv_anti₀ h.pos (h.low x)

/-- **`∇((g₁/g₂) v) = (g₁/g₂)(∇v - v a₂ + v a₁)` weakly**, for `v, ∇v, v a₁, v a₂ ∈ L²_loc`. -/
theorem hasWeakGrad_ratio_mul {c₀ c C : ℝ} {g₁ g₂ : R3 → ℝ} {dg₁ dg₂ a₁ a₂ : R3 → R3}
    (hG₁ : HabCond c₀ c C g₁ dg₁ a₁) (hG₂ : HabCond c₀ c C g₂ dg₂ a₂)
    {v : R3 → ℝ} {dv : R3 → R3} (hv : MemL2Loc v) (hdv : MemL2LocV dv)
    (hvw : HasWeakGrad v dv) (hva₂ : MemL2LocV fun x => v x • a₂ x) :
    HasWeakGrad (fun x => (c₀ + g₁ x) / (c₀ + g₂ x) * v x)
      (fun x => ((c₀ + g₁ x) / (c₀ + g₂ x)) • (dv x - v x • a₂ x + v x • a₁ x)) := by
  have h1 := hasWeakGrad_inv_mul hG₂.c0 hG₂.pos hG₂.mem hG₂.dmem hG₂.wg hG₂.low hv
    (MemL2LocV.inner_const hdv) hvw
  have hinvm : AEStronglyMeasurable (fun x => (c₀ + g₂ x)⁻¹) volume := hG₂.aesm.inv₀
  have hu : MemL2Loc fun x => (c₀ + g₂ x)⁻¹ * v x :=
    MemL2Loc.bdd_mul hv hinvm (habCond_inv_abs_le hG₂)
  have hdu_eq : (fun x => (c₀ + g₂ x)⁻¹ • dv x - (v x * ((c₀ + g₂ x) ^ 2)⁻¹) • dg₂ x) =
      fun x => (c₀ + g₂ x)⁻¹ • (dv x - v x • a₂ x) := by
    funext x
    have hp := (hG₂.pos_at x).ne'
    rw [hG₂.dg_eq x, smul_sub, smul_smul, smul_smul]
    congr 2
    field_simp
  have hdu : MemL2LocV fun x => (c₀ + g₂ x)⁻¹ • dv x - (v x * ((c₀ + g₂ x) ^ 2)⁻¹) • dg₂ x := by
    rw [hdu_eq]; exact MemL2LocV.bdd_smul (MemL2LocV.sub hdv hva₂) hinvm (habCond_inv_abs_le hG₂)
  have h2 := hasWeakGrad_const_add_mul c₀ hG₁.mem hG₁.dmem hG₁.wg hu (MemL2LocV.inner_const hdu) h1
  convert h2 using 1
  · funext x; rw [div_eq_mul_inv]; ring
  · funext x
    have hp := (hG₂.pos_at x).ne'
    rw [hG₁.dg_eq x, hG₂.dg_eq x]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp

end Ratio

/-! ## Section 4: Brown's identity in conductivity form -/

section BrownConductivity

/-- Pointwise algebra: the equation of `v₁` tested with `χ w`, `w = r v₂`,
`∇w = r (∇v₂ - v₂ a₂ + v₂ a₁)`, is `χ r ⟪D₁, D₂⟫ + r v₂ ⟪D₁, ∇χ⟫`. -/
theorem ratio_pointwise (dv₁ dv₂ g a₁ a₂ : R3) (v₁ v₂ χ r : ℝ) :
    inner ℝ dv₁ (χ • (r • (dv₂ - v₂ • a₂ + v₂ • a₁)) + (r * v₂) • g) +
      (‖a₁‖ ^ 2 * (v₁ * (χ * (r * v₂))) -
        inner ℝ ((χ * (r * v₂)) • dv₁ + v₁ • (χ • (r • (dv₂ - v₂ • a₂ + v₂ • a₁)) +
          (r * v₂) • g)) a₁) =
    χ * r * inner ℝ (dv₁ - v₁ • a₁) (dv₂ - v₂ • a₂) + r * v₂ * inner ℝ (dv₁ - v₁ • a₁) g := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm dv₂ a₁, real_inner_comm a₂ a₁, real_inner_comm g a₁]
  ring

theorem habCond_ratio_abs_le {c₀ c C : ℝ} {g₁ g₂ : R3 → ℝ} {dg₁ dg₂ a₁ a₂ : R3 → R3}
    (hG₁ : HabCond c₀ c C g₁ dg₁ a₁) (hG₂ : HabCond c₀ c C g₂ dg₂ a₂) (x : R3) :
    |(c₀ + g₁ x) / (c₀ + g₂ x)| ≤ C * c⁻¹ := by
  rw [div_eq_mul_inv, abs_mul]
  exact mul_le_mul (hG₁.abs_le x) (habCond_inv_abs_le hG₂ x) (abs_nonneg _)
    ((abs_nonneg _).trans (hG₁.abs_le x))

/-- **Brown's identity, conductivity form.** If `g₀₁ = g₀₂` outside an open `U` containing the
supports of `a₁, a₂`, on which a smooth compactly supported `χ` is `1`, then
`⟨q₁ - q₂, v₁v₂⟩ = ∫ (g₁/g₂ - g₂/g₁) ⟪∇v₁ - v₁a₁, ∇v₂ - v₂a₂⟫`
`= ∫ (γ₁ - γ₂) ⟪∇u₁, ∇u₂⟫` for `u_i = g_i⁻¹ v_i`. -/
theorem habBrownGap_eq_conductivity {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) {c₀ c C : ℝ} {g₀₁ g₀₂ : R3 → ℝ}
    {dg₀₁ dg₀₂ : R3 → R3} (hG₁ : HabCond c₀ c C g₀₁ dg₀₁ a₁)
    (hG₂ : HabCond c₀ c C g₀₂ dg₀₂ a₂) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {U : Set R3}
    (hU : IsOpen U) (h₁ : tsupport a₁ ⊆ U) (h₂ : tsupport a₂ ⊆ U) (hχU : ∀ x ∈ U, χ x = 1)
    (hg : ∀ x ∉ U, g₀₁ x = g₀₂ x) :
    Integrable (fun x => ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
      inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x)) volume ∧
    habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ =
      ∫ x, ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
        inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x) := by
  have hgap := habBrownGap_eq_neg_wronskian hp hχ hχc hU h₁ h₂ hχU
  obtain ⟨h1a, h2a, h1d, h2d⟩ := hp.locInt
  obtain ⟨⟨⟨hs₁, hs₂, -⟩, ⟨-, hv₁2, hdv₁2, hva₁⟩, ⟨-, hv₂2, hdv₂2, hva₂⟩⟩, hx₁, hx₂⟩ := hp
  have hw₁ : HasWeakGrad v₁ dv₁ := hs₁.2.2.2.2.2.2.2.1
  have hw₂ : HasWeakGrad v₂ dv₂ := hs₂.2.2.2.2.2.2.2.1
  have hr₁m : AEStronglyMeasurable (fun x => (c₀ + g₀₁ x) / (c₀ + g₀₂ x)) volume :=
    (hG₁.aesm.aemeasurable.div hG₂.aesm.aemeasurable).aestronglyMeasurable
  have hr₂m : AEStronglyMeasurable (fun x => (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) volume :=
    (hG₂.aesm.aemeasurable.div hG₁.aesm.aemeasurable).aestronglyMeasurable
  have hr₁b := habCond_ratio_abs_le hG₁ hG₂
  have hr₂b := habCond_ratio_abs_le hG₂ hG₁
  -- the tested equations
  have hww₁ := hasWeakGrad_ratio_mul hG₁ hG₂ hv₂2 hdv₂2 hw₂ hva₂
  have hww₂ := hasWeakGrad_ratio_mul hG₂ hG₁ hv₁2 hdv₁2 hw₁ hva₁
  have hW₁2 := MemL2Loc.bdd_mul hv₂2 hr₁m hr₁b
  have hW₂2 := MemL2Loc.bdd_mul hv₁2 hr₂m hr₂b
  have hdW₁2 := MemL2LocV.bdd_smul (MemL2LocV.add (MemL2LocV.sub hdv₂2 hva₂) hx₁) hr₁m hr₁b
  have hdW₂2 := MemL2LocV.bdd_smul (MemL2LocV.add (MemL2LocV.sub hdv₁2 hva₁) hx₂) hr₂m hr₂b
  obtain ⟨hJ1, hE1⟩ := HabWeakSolR.apply_mul hs₁ hdv₁2 hva₁ hχ hχc
    (MemL2Loc.locallyIntegrable hW₁2) (MemL2LocV.locallyIntegrable hdW₁2) hW₁2 hdW₁2 hww₁
    ((locallyIntegrable_bdd_mul h1a hr₁m hr₁b).congr (Eventually.of_forall fun x => by ring))
    ((locallyIntegrable_bdd_mul h1d hr₁m hr₁b).congr (Eventually.of_forall fun x => by ring))
  obtain ⟨hJ2, hE2⟩ := HabWeakSolR.apply_mul hs₂ hdv₂2 hva₂ hχ hχc
    (MemL2Loc.locallyIntegrable hW₂2) (MemL2LocV.locallyIntegrable hdW₂2) hW₂2 hdW₂2 hww₂
    ((locallyIntegrable_bdd_mul h2a hr₂m hr₂b).congr (Eventually.of_forall fun x => by ring))
    ((locallyIntegrable_bdd_mul h2d hr₂m hr₂b).congr (Eventually.of_forall fun x => by ring))
  -- the collar Wronskian is integrable
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀K⟩ := exists_cutoff hχc
  have hWr : Integrable (fun x => v₂ x * inner ℝ (dv₁ x) (gradient χ x) -
      v₁ x * inner ℝ (dv₂ x) (gradient χ x)) volume := by
    have i1 := integrable_mul_of_memLp_two (hv₂2 χ₀ hχ₀ hχ₀c)
      (memLp_inner_gradient hdv₁2 hs₁.2.1.aestronglyMeasurable hχ hχc)
    have i2 := integrable_mul_of_memLp_two (hv₁2 χ₀ hχ₀ hχ₀c)
      (memLp_inner_gradient hdv₂2 hs₂.2.1.aestronglyMeasurable hχ hχc)
    refine (i1.sub i2).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport χ
    · simp [hχ₀K x hx]
    · simp only [Pi.sub_apply, gradient_of_notMem_tsupport hx, inner_zero_right, mul_zero,
        sub_zero]
  -- pointwise: `J₁ - J₂ = F + Wronskian`
  have hpt : ∀ x, (inner ℝ (dv₁ x) (χ x • (((c₀ + g₀₁ x) / (c₀ + g₀₂ x)) •
        (dv₂ x - v₂ x • a₂ x + v₂ x • a₁ x)) + ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) * v₂ x) •
          gradient χ x) +
      (‖a₁ x‖ ^ 2 * (v₁ x * (χ x * ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) * v₂ x))) -
        inner ℝ ((χ x * ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) * v₂ x)) • dv₁ x +
          v₁ x • (χ x • (((c₀ + g₀₁ x) / (c₀ + g₀₂ x)) • (dv₂ x - v₂ x • a₂ x + v₂ x • a₁ x)) +
            ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) * v₂ x) • gradient χ x)) (a₁ x))) -
      (inner ℝ (dv₂ x) (χ x • (((c₀ + g₀₂ x) / (c₀ + g₀₁ x)) •
        (dv₁ x - v₁ x • a₁ x + v₁ x • a₂ x)) + ((c₀ + g₀₂ x) / (c₀ + g₀₁ x) * v₁ x) •
          gradient χ x) +
      (‖a₂ x‖ ^ 2 * (v₂ x * (χ x * ((c₀ + g₀₂ x) / (c₀ + g₀₁ x) * v₁ x))) -
        inner ℝ ((χ x * ((c₀ + g₀₂ x) / (c₀ + g₀₁ x) * v₁ x)) • dv₂ x +
          v₂ x • (χ x • (((c₀ + g₀₂ x) / (c₀ + g₀₁ x)) • (dv₁ x - v₁ x • a₁ x + v₁ x • a₂ x)) +
            ((c₀ + g₀₂ x) / (c₀ + g₀₁ x) * v₁ x) • gradient χ x)) (a₂ x))) =
      ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
          inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x) +
        (v₂ x * inner ℝ (dv₁ x) (gradient χ x) - v₁ x * inner ℝ (dv₂ x) (gradient χ x)) := by
    intro x
    rw [ratio_pointwise, ratio_pointwise, real_inner_comm (dv₁ x - v₁ x • a₁ x)]
    by_cases hx : x ∈ U
    · rw [hχU x hx, gradient_eq_zero_of_eqOn_one hU hχU hx]
      simp only [inner_zero_right, mul_zero, add_zero]
      ring
    · have e1 : a₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (h₁ h)
      have e2 : a₂ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (h₂ h)
      have hr : (c₀ + g₀₁ x) / (c₀ + g₀₂ x) = 1 := by
        rw [hg x hx]; exact div_self (hG₂.pos_at x).ne'
      have hr' : (c₀ + g₀₂ x) / (c₀ + g₀₁ x) = 1 := by
        rw [hg x hx]; exact div_self (hG₂.pos_at x).ne'
      rw [hr, hr', e1, e2]
      simp only [smul_zero, sub_zero, sub_self, zero_mul, zero_add, one_mul]
      ring
  have hF : Integrable (fun x => ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
      inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x)) volume :=
    ((hJ1.sub hJ2).sub hWr).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; rw [hpt x]; ring)
  refine ⟨hF, ?_⟩
  have hsum : (∫ x, ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
      inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x)) +
      habWronskian χ v₁ dv₁ v₂ dv₂ = 0 := by
    unfold habWronskian
    rw [← integral_add hF hWr, ← sub_zero (0 : ℝ)]
    nth_rewrite 1 [← hE1]
    rw [← hE2, ← integral_sub hJ1 hJ2]
    congr 1; funext x; exact (hpt x).symm
  rw [hgap]; linarith

/-- The collar Wronskian in conductivity form. -/
theorem habWronskian_eq_neg_conductivity {a₁ a₂ : R3 → R3} {v₁ v₂ : R3 → ℝ}
    {dv₁ dv₂ : R3 → R3} (hp : HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂) {c₀ c C : ℝ}
    {g₀₁ g₀₂ : R3 → ℝ} {dg₀₁ dg₀₂ : R3 → R3} (hG₁ : HabCond c₀ c C g₀₁ dg₀₁ a₁)
    (hG₂ : HabCond c₀ c C g₀₂ dg₀₂ a₂) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) {U : Set R3}
    (hU : IsOpen U) (h₁ : tsupport a₁ ⊆ U) (h₂ : tsupport a₂ ⊆ U) (hχU : ∀ x ∈ U, χ x = 1)
    (hg : ∀ x ∉ U, g₀₁ x = g₀₂ x) :
    -habWronskian χ v₁ dv₁ v₂ dv₂ =
      ∫ x, ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
        inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x) := by
  rw [← habBrownGap_eq_neg_wronskian hp hχ hχc hU h₁ h₂ hχU]
  exact (habBrownGap_eq_conductivity hp hG₁ hG₂ hχ hχc hU h₁ h₂ hχU hg).2

end BrownConductivity

/-! ## Section 5: the exponential bridge `γ = exp (2 f)` -/

section ExpBridge

theorem abs_exp_sub_one_le_mul (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.add_one_le_exp t])]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 ht])]
    have h1 := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- A weak gradient scales with a constant. -/
theorem hasWeakGrad_const_mul' (L : ℝ) {f : R3 → ℝ} {df : R3 → R3} (h : HasWeakGrad f df) :
    HasWeakGrad (fun x => L * f x) (fun x => L • df x) := by
  intro φ hφ hφc e
  have := h φ hφ hφc e
  simp only [real_inner_smul_left, mul_assoc, integral_const_mul, this]
  ring

/-- **Exponential bridge.** If `|f| ≤ K`, `f ∈ L²`, `∇f = a ∈ L²` weakly, then `g = exp f`
(so `γ = g² = exp (2 f)`) is conductivity data with `c₀ = 1`, `g₀ = exp f - 1`,
`∇g₀ = exp f • a`, bounds `exp (-K) ≤ g ≤ exp K`, and `a = ∇g₀ / g`. -/
theorem habCond_of_exp {f : R3 → ℝ} {a : R3 → R3} {K : ℝ} (hK : ∀ x, |f x| ≤ K)
    (hf : MemLp f 2 volume) (ha : MemLp a 2 volume) (hw : HasWeakGrad f a) :
    HabCond 1 (Real.exp (-K)) (Real.exp K) (fun x => Real.exp (f x) - 1)
      (fun x => Real.exp (f x) • a x) a := by
  have hK0 : ∀ x, -K ≤ f x ∧ f x ≤ K := fun x => abs_le.1 (hK x)
  have hEb : ∀ x, ‖Real.exp (f x)‖ ≤ Real.exp K := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hK0 x).2
  -- a smooth bounded `S` with `S = exp - 1` near `[-K, K]` and `|S'| ≤ 1`, up to a constant
  let ρ : ContDiffBump (0 : ℝ) := ⟨|K| + 1, |K| + 2, by positivity, by linarith⟩
  set S0 : ℝ → ℝ := fun t => ρ t * (Real.exp t - 1) with hS0
  have hS0d : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S0 :=
    ρ.contDiff.mul (Real.contDiff_exp.sub contDiff_const)
  have hS0c : HasCompactSupport S0 := ρ.hasCompactSupport.mul_right
  obtain ⟨B0, hB0⟩ := hS0d.continuous.bounded_above_of_compact_support hS0c
  obtain ⟨B1, hB1⟩ := (hS0d.continuous_deriv (by simp)).bounded_above_of_compact_support
    hS0c.deriv
  set L : ℝ := max 1 B1 with hL
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  set S : ℝ → ℝ := fun t => L⁻¹ * S0 t with hSdef
  have hSd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := contDiff_const.mul hS0d
  have hdS : ∀ t, deriv S t = L⁻¹ * deriv S0 t := fun t =>
    deriv_const_mul _ ((hS0d.differentiable (by simp)) t)
  have hSb : ∀ t, |S t| ≤ L⁻¹ * B0 := fun t => by
    rw [hSdef, abs_mul, abs_of_pos (inv_pos.2 hL0)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB0 t)
      (inv_pos.2 hL0).le
  have hS' : ∀ t, |deriv S t| ≤ 1 := fun t => by
    rw [hdS, abs_mul, abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0, mul_one]
    exact ((by simpa [Real.norm_eq_abs] using hB1 t) : |deriv S0 t| ≤ B1).trans
      (le_max_right _ _)
  have hcomp := hasWeakGrad_const_mul' L (hasWeakGrad_comp hSd hSb hS' hf ha hw)
  -- `S0 = exp - 1` near every value of `f`
  have hnear : ∀ x, S0 =ᶠ[𝓝 (f x)] fun t => Real.exp t - 1 := fun x => by
    have hball : Metric.ball (0 : ℝ) (|K| + 1) ∈ 𝓝 (f x) := Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      linarith [hK x, le_abs_self K])
    filter_upwards [hball] with t ht
    change ρ t * (Real.exp t - 1) = _
    rw [ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_mul]
  have hv : ∀ x, L * S (f x) = Real.exp (f x) - 1 := fun x => by
    rw [hSdef, ← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul]; exact (hnear x).eq_of_nhds
  have hdv : ∀ x, L • (deriv S (f x) • a x) = Real.exp (f x) • a x := fun x => by
    rw [smul_smul, hdS, ← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul, (hnear x).deriv_eq]
    congr 1
    rw [deriv_sub_const, Real.deriv_exp]
  refine ⟨one_ne_zero, Real.exp_pos _, ?_, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · refine hf.of_le_mul (c := Real.exp K) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
        aestronglyMeasurable_const
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_exp_sub_one_le_mul (f x)).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (hK x)) (abs_nonneg _))
  · refine ha.of_le_mul (c := Real.exp K) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable).smul
        ha.aestronglyMeasurable
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hEb x) (norm_nonneg _)
  · have e1 : (fun x => Real.exp (f x) - 1) = fun x => L * S (f x) := funext fun x => (hv x).symm
    have e2 : (fun x => Real.exp (f x) • a x) = fun x => L • (deriv S (f x) • a x) :=
      funext fun x => (hdv x).symm
    rw [e1, e2]; exact hcomp
  · simp only [add_sub_cancel]; exact Real.exp_le_exp.2 (by linarith [(hK0 x).1])
  · simp only [add_sub_cancel]; exact Real.exp_le_exp.2 (hK0 x).2
  · simp only [add_sub_cancel]; rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

end ExpBridge

end MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
