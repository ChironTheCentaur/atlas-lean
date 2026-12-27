/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D

/-! # D2: from one ball near the sphere to a whole spherical shell (three-ball chain).

`w` has local smooth harmonic representatives on balls `B(x, 4ρ)` centred in the shell
`r₁ ≤ |x| ≤ r₂`, is `L²`-bounded by `M` on the balls `B̄(x, 3ρ)`, and is `δ₀`-small on `B̄(a, ρ)` for
one point `a` of the outer sphere `|a| = r₂`. Then it is small on every ball `B̄(b, ρ)` centred in the
shell (`shell_chain`) and on the thinner shell `r₁ + ρ ≤ |x| ≤ r₂ - ρ` (`setIntegral_shell_sq_le`).

The chain runs `a → r₂ e → r₂ (b/|b|) → b`: two arcs of the sphere `|x| = r₂` (normalised straight
segments between unit vectors at a non-obtuse angle) and one radial segment. -/
set_option autoImplicit false
@[expose] public noncomputable section
namespace MathlibExt.Analysis.Scattering.DisjointPatchShellChain3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D

/-- The closed spherical shell `{r₁ ≤ |x| ≤ r₂}`. -/
def shellSet (r₁ r₂ : ℝ) : Set R3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

/-! ## A chain along any finite sequence of points -/

/-- `segment_chain` for an arbitrary sequence of points with steps at most `ρ`. -/
theorem seq_chain {w : R3 → ℝ} {F : Set R3} {ρ M δ : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hrep : ∀ x ∈ F, ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ F, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    (x : ℕ → R3) (hxF : ∀ i ≤ N, x i ∈ F) (hstep : ∀ i < N, dist (x (i + 1)) (x i) ≤ ρ)
    (h0 : ∫ y in closedBall (x 0) ρ, w y ^ 2 ≤ δ) :
    ∫ y in closedBall (x N) ρ, w y ^ 2 ≤ δ ^ (chainExponent ^ N) * M ^ (1 - chainExponent ^ N) := by
  classical
  set U : ℕ → R3 → ℝ := fun i => if h : x i ∈ F then (hrep _ h).choose else 0
  have hU : ∀ i, ContDiff ℝ ∞ (U i) := by
    intro i
    by_cases h : x i ∈ F
    · simp only [U, h, dite_true]; exact (hrep _ h).choose_spec.1
    · simp only [U, h, dite_false]; exact contDiff_const
  have hspec : ∀ i ≤ N, (∀ y ∈ ball (x i) (4 * ρ), Δ (U i) y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball (x i) (4 * ρ))), w y = U i y := by
    intro i hi
    have h := hxF i hi
    simp only [U, h, dite_true]
    exact (hrep _ h).choose_spec.2
  exact harmonic_chain_ae U hU hρ hM hδ x N (fun i hi ↦ (hspec i hi.le).1)
    (fun i hi ↦ (hspec i hi.le).2) hstep (fun i hi ↦ hbig _ (hxF i hi.le)) h0

/-! ## Geometry of the shell -/

/-- Normalisation `y ↦ y / |y|` (`0 ↦ 0`). -/
def nrm (y : R3) : R3 := ‖y‖⁻¹ • y

theorem norm_nrm {y : R3} (hy : y ≠ 0) : ‖nrm y‖ = 1 := by
  unfold nrm
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

theorem nrm_of_norm_one {y : R3} (hy : ‖y‖ = 1) : nrm y = y := by
  simp [nrm, hy]

/-- `|y/|y| - y'/|y'|| ≤ 2 |y - y'| / |y|`. -/
theorem norm_nrm_sub_le {y y' : R3} (hy : y ≠ 0) :
    ‖nrm y' - nrm y‖ ≤ 2 * ‖y' - y‖ / ‖y‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_cases hy' : y' = 0
  · subst hy'
    simp only [nrm, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_div_assoc, div_self hn.ne']
    norm_num
  have hn' : 0 < ‖y'‖ := norm_pos_iff.2 hy'
  have key : nrm y' - nrm y = ‖y‖⁻¹ • (y' - y) + (‖y'‖⁻¹ - ‖y‖⁻¹) • y' := by
    simp only [nrm, smul_sub, sub_smul]; abel
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h2 : |‖y'‖⁻¹ - ‖y‖⁻¹| * ‖y'‖ = |‖y‖ - ‖y'‖| / ‖y‖ := by
    rw [inv_sub_inv hn'.ne' hn.ne', abs_div, abs_of_pos (mul_pos hn' hn)]
    field_simp
  have h3 : |‖y‖ - ‖y'‖| ≤ ‖y' - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le y' y
  rw [h2]
  have : ‖y‖⁻¹ * ‖y' - y‖ + |‖y‖ - ‖y'‖| / ‖y‖ ≤ ‖y' - y‖ / ‖y‖ + ‖y' - y‖ / ‖y‖ := by
    rw [inv_mul_eq_div]
    gcongr
  linarith [show ‖y' - y‖ / ‖y‖ + ‖y' - y‖ / ‖y‖ = 2 * ‖y' - y‖ / ‖y‖ by ring]

/-- The straight path between two unit vectors at a non-obtuse angle stays at norm `≥ 1/2`. -/
theorem half_le_norm_lerp {u e : R3} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : 0 ≤ ⟪u, e⟫)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 1 / 2 ≤ ‖(1 - τ) • u + τ • e‖ := by
  have hsq : ‖(1 - τ) • u + τ • e‖ ^ 2 =
      (1 - τ) ^ 2 + τ ^ 2 + 2 * ((1 - τ) * τ) * ⟪u, e⟫ := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hu, he]
    simp only [Real.norm_eq_abs, conj_trivial, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
    ring
  have hpos : 0 ≤ (1 - τ) * τ * ⟪u, e⟫ := mul_nonneg (mul_nonneg (by linarith) h0) hue
  have : (1 / 2 : ℝ) ^ 2 ≤ ‖(1 - τ) • u + τ • e‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg (τ - 1 / 2)]
  nlinarith [norm_nonneg ((1 - τ) • u + τ • e)]

/-- Two unit vectors have a common unit vector at a non-obtuse angle to both. -/
theorem exists_common_dir {u w : R3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ e : R3, ‖e‖ = 1 ∧ 0 ≤ ⟪u, e⟫ ∧ 0 ≤ ⟪w, e⟫ := by
  by_cases hs : u + w = 0
  · -- `w = -u`: take a unit vector orthogonal to `u`.
    have hw' : w = -u := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hs
    have hfin : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := by
      have h3 : Module.finrank ℝ R3 = 2 + 1 := by simp
      have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨h3⟩
      exact Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := R3) (n := 2)
        (ne_zero_of_norm_ne_zero (by rw [hu]; norm_num))
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ u)ᗮ) (by
      intro h; rw [h, finrank_bot] at hfin; norm_num at hfin)
    have hvu : ⟪u, v⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u) hv
    refine ⟨nrm v, norm_nrm hv0, ?_, ?_⟩
    · simp [nrm, inner_smul_right, hvu]
    · simp [nrm, hw', inner_smul_right, inner_neg_left, hvu]
  · refine ⟨nrm (u + w), norm_nrm hs, ?_, ?_⟩
    · simp only [nrm, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu]
      have := real_inner_le_norm u w
      have h' := neg_le_of_abs_le (abs_real_inner_le_norm u w)
      rw [hu, hw] at h'
      exact mul_nonneg (by positivity) (by nlinarith)
    · simp only [nrm, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hw]
      have h' := neg_le_of_abs_le (abs_real_inner_le_norm w u)
      rw [hu, hw] at h'
      exact mul_nonneg (by positivity) (by nlinarith)

/-- The arc leg: `j ↦ r • nrm ((1 - j/K) u + (j/K) e)`. -/
def arcLeg (r : ℝ) (u e : R3) (K : ℕ) (j : ℕ) : R3 :=
  r • nrm ((1 - (j : ℝ) / K) • u + ((j : ℝ) / K) • e)

theorem arcLeg_props {r : ℝ} (hr : 0 < r) {u e : R3} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : 0 ≤ ⟪u, e⟫) {K : ℕ} (hK : 0 < K) {ρ : ℝ} (hlen : 8 * r ≤ K * ρ) :
    arcLeg r u e K 0 = r • u ∧ arcLeg r u e K K = r • e ∧
      (∀ j ≤ K, ‖arcLeg r u e K j‖ = r) ∧
      ∀ j < K, dist (arcLeg r u e K (j + 1)) (arcLeg r u e K j) ≤ ρ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hy : ∀ j ≤ K, (1 : ℝ) / 2 ≤ ‖(1 - (j : ℝ) / K) • u + ((j : ℝ) / K) • e‖ := fun j hj =>
    half_le_norm_lerp hu he hue (by positivity)
      (by rw [div_le_one hK']; exact_mod_cast hj)
  have hne : ∀ j ≤ K, (1 - (j : ℝ) / K) • u + ((j : ℝ) / K) • e ≠ 0 := fun j hj h => by
    have := hy j hj; rw [h, norm_zero] at this; norm_num at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [arcLeg, nrm_of_norm_one hu]
  · simp [arcLeg, div_self hK'.ne', nrm_of_norm_one he]
  · intro j hj
    rw [arcLeg, norm_smul, norm_nrm (hne j hj), Real.norm_eq_abs, abs_of_pos hr, mul_one]
  · intro j hj
    rw [dist_eq_norm, arcLeg, arcLeg, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := norm_nrm_sub_le (y' := (1 - ((j + 1 : ℕ) : ℝ) / K) • u + (((j + 1 : ℕ) : ℝ) / K) • e)
      (hne j hj.le)
    have hd : (1 - ((j + 1 : ℕ) : ℝ) / K) • u + (((j + 1 : ℕ) : ℝ) / K) • e -
        ((1 - (j : ℝ) / K) • u + ((j : ℝ) / K) • e) = (1 / (K : ℝ)) • (e - u) := by
      push_cast
      rw [smul_sub]
      simp only [sub_smul, add_smul, one_smul]
      field_simp
      module
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have heu : ‖e - u‖ ≤ 2 := (norm_sub_le e u).trans (by rw [hu, he]; norm_num)
    have hyj := hy j hj.le
    have h2 : 2 * (1 / (K : ℝ) * ‖e - u‖) / ‖(1 - (j : ℝ) / K) • u + ((j : ℝ) / K) • e‖ ≤
        8 / K := by
      rw [div_le_div_iff₀ (by linarith) hK']
      have : 1 / (K : ℝ) * ‖e - u‖ * K = ‖e - u‖ := by field_simp
      nlinarith
    have h3 : r * (8 / K) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ hK']; linarith
    calc r * ‖nrm _ - nrm _‖ ≤ r * (8 / K) := mul_le_mul_of_nonneg_left (h1.trans h2) hr.le
      _ ≤ ρ := h3

/-- The radial leg: `j ↦ ((1 - j/K) r + (j/K) s) • w`. -/
def radLeg (r s : ℝ) (w : R3) (K : ℕ) (j : ℕ) : R3 :=
  ((1 - (j : ℝ) / K) * r + ((j : ℝ) / K) * s) • w

theorem radLeg_props {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) {w : R3} (hw : ‖w‖ = 1) {K : ℕ}
    (hK : 0 < K) {ρ : ℝ} (hlen : r ≤ K * ρ) :
    radLeg r s w K 0 = r • w ∧ radLeg r s w K K = s • w ∧
      (∀ j ≤ K, s ≤ ‖radLeg r s w K j‖ ∧ ‖radLeg r s w K j‖ ≤ r) ∧
      ∀ j < K, dist (radLeg r s w K (j + 1)) (radLeg r s w K j) ≤ ρ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨by simp [radLeg], by simp [radLeg, div_self hK'.ne'], ?_, ?_⟩
  · intro j hj
    have ht0 : 0 ≤ (j : ℝ) / K := by positivity
    have ht1 : (j : ℝ) / K ≤ 1 := by rw [div_le_one hK']; exact_mod_cast hj
    have hc : (1 - (j : ℝ) / K) * r + ((j : ℝ) / K) * s =
        s + (1 - (j : ℝ) / K) * (r - s) := by ring
    have hc0 : 0 ≤ (1 - (j : ℝ) / K) * (r - s) := mul_nonneg (by linarith) (by linarith)
    rw [radLeg, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg (by rw [hc]; linarith)]
    constructor
    · rw [hc]; linarith
    · nlinarith
  · intro j hj
    rw [dist_eq_norm, radLeg, radLeg, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs]
    have : (1 - ((j + 1 : ℕ) : ℝ) / K) * r + (((j + 1 : ℕ) : ℝ) / K) * s -
        ((1 - (j : ℝ) / K) * r + ((j : ℝ) / K) * s) = -((r - s) / K) := by
      push_cast; field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hK'.le), div_le_iff₀ hK']
    nlinarith

/-! ## The chain over the shell -/

open Laplacian in
/-- **Smallness spreads from one ball at the outer sphere to every ball of the shell.** -/
theorem shell_chain {w : R3 → ℝ} {r₁ r₂ ρ M δ₀ : ℝ} {K : ℕ} (hK : 0 < K) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (hr₁ : 0 < r₁) (hlen : 8 * r₂ ≤ K * ρ)
    (hrep : ∀ x ∈ shellSet r₁ r₂, ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ shellSet r₁ r₂, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    {a : R3} (ha : ‖a‖ = r₂) (h0 : ∫ y in closedBall a ρ, w y ^ 2 ≤ δ₀)
    {b : R3} (hb : b ∈ shellSet r₁ r₂) :
    ∫ y in closedBall b ρ, w y ^ 2 ≤
      δ₀ ^ (chainExponent ^ (3 * K)) * M ^ (1 - chainExponent ^ (3 * K)) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  have hr₂ : 0 < r₂ := hr₁.trans_le (hb.1.trans hb.2)
  have hb0 : 0 < ‖b‖ := hr₁.trans_le hb.1
  set u : R3 := r₂⁻¹ • a with hu_def
  set v : R3 := ‖b‖⁻¹ • b with hv_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, ha, Real.norm_eq_abs,
    abs_of_pos hr₂, inv_mul_cancel₀ hr₂.ne']
  have hv : ‖v‖ = 1 := by rw [hv_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hb0.ne']
  have hau : r₂ • u = a := by rw [hu_def, smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]
  have hbv : ‖b‖ • v = b := by rw [hv_def, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
  obtain ⟨e, he, hue, hve⟩ := exists_common_dir hu hv
  have hve' : 0 ≤ ⟪e, v⟫ := by rwa [real_inner_comm]
  obtain ⟨A0, AK, An, Ad⟩ := arcLeg_props hr₂ hu he hue hK hlen
  obtain ⟨B0, BK, Bn, Bd⟩ := arcLeg_props hr₂ he hv hve' hK hlen
  obtain ⟨C0, CK, Cn, Cd⟩ := radLeg_props hb0.le hb.2 hv hK (ρ := ρ) (by
    have : (0 : ℝ) ≤ r₂ := hr₂.le; nlinarith)
  set t := chainExponent ^ K with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ hθ0.le hθ1 hK.ne'
  have hr₁₂ : r₁ ≤ r₂ := hb.1.trans hb.2
  have inS : ∀ {x : R3}, ‖x‖ = r₂ → x ∈ shellSet r₁ r₂ := fun hx => ⟨by rw [hx]; exact hr₁₂, hx.le⟩
  -- leg 1: `a → r₂ e`
  have e₁ := seq_chain (N := K) hρ hM hδ₀ hrep hbig (arcLeg r₂ u e K)
    (fun j hj => inS (An j hj)) Ad (by rw [A0, hau]; exact h0)
  rw [AK] at e₁
  -- leg 2: `r₂ e → r₂ v`
  have e₂ := seq_chain (N := K) (δ := δ₀ ^ t * M ^ (1 - t)) hρ hM (by positivity) hrep hbig (arcLeg r₂ e v K)
    (fun j hj => inS (Bn j hj)) Bd (by rw [B0]; exact e₁)
  rw [BK, rpow_chain_compose hδ₀ hM ht1.le ht0 ht1] at e₂
  have htt : t * t ≤ 1 := by nlinarith
  -- leg 3: `r₂ v → b`
  have e₃ := seq_chain (N := K) (δ := δ₀ ^ (t * t) * M ^ (1 - t * t)) hρ hM (by positivity) hrep hbig (radLeg r₂ ‖b‖ v K)
    (fun j hj => ⟨hb.1.trans (Cn j hj).1, (Cn j hj).2⟩) Cd (by rw [C0]; exact e₂)
  rw [CK, hbv, rpow_chain_compose hδ₀ hM htt ht0 ht1] at e₃
  have hp : chainExponent ^ (3 * K) = t * t * t := by rw [ht, pow_mul']; ring
  rwa [hp]

/-! ## The shell integral -/

theorem mem_frameSet_of_norm_le {x : R3} {r : ℝ} (hx : ‖x‖ ≤ r) : x ∈ frameSet 0 r :=
  ⟨supNorm3_nonneg x, (supNorm3_le_norm x).trans hx⟩

open Classical in
/-- Grid points (of the cube `[-r₂, r₂]³`, spacing `ρ/2`) lying in the shell `shellSet r₁ r₂`. -/
def shellGrid (r₁ r₂ ρ : ℝ) : Finset R3 :=
  (frameGrid 0 (r₂ - ρ) ρ).filter (· ∈ shellSet r₁ r₂)

theorem card_shellGrid_le (r₁ r₂ ρ : ℝ) :
    (shellGrid r₁ r₂ ρ).card ≤ (gridN (r₂ - ρ) ρ + 1) ^ 3 := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_frameGrid_le _ _ _)

theorem shellGrid_subset {r₁ r₂ ρ : ℝ} {p : R3} (hp : p ∈ shellGrid r₁ r₂ ρ) :
    p ∈ shellSet r₁ r₂ := by
  classical
  exact (Finset.mem_filter.1 hp).2

theorem exists_shellGrid_near {r₁ r₂ ρ : ℝ} (hρ : 0 < ρ) {x : R3}
    (hx : x ∈ shellSet (r₁ + ρ) (r₂ - ρ)) : ∃ p ∈ shellGrid r₁ r₂ ρ, x ∈ closedBall p ρ := by
  classical
  obtain ⟨p, hp, hxp⟩ := exists_frameGrid_near hρ (mem_frameSet_of_norm_le hx.2)
  have hd : ‖x - p‖ ≤ ρ := by rw [← dist_eq_norm]; exact hxp
  have h1 := norm_sub_norm_le x p
  have h2 := norm_sub_norm_le p x
  rw [norm_sub_rev] at h2
  refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_, ?_⟩, hxp⟩
  · linarith [hx.1]
  · linarith [hx.2]

theorem measurableSet_shellSet (r₁ r₂ : ℝ) : MeasurableSet (shellSet r₁ r₂) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem setIntegral_shell_le_card_mul {r₁ r₂ ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {g : R3 → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgi : ∀ p ∈ shellSet r₁ r₂, IntegrableOn g (closedBall p ρ))
    (hball : ∀ p ∈ shellSet r₁ r₂, ∫ x in closedBall p ρ, g x ≤ M) :
    ∫ x in shellSet (r₁ + ρ) (r₂ - ρ), g x ≤ ((gridN (r₂ - ρ) ρ + 1) ^ 3 : ℕ) * M := by
  classical
  have hle : ∫ x in shellSet (r₁ + ρ) (r₂ - ρ), g x ≤
      ∑ p ∈ shellGrid r₁ r₂ ρ, ∫ x in closedBall p ρ, g x := by
    rw [← integral_indicator (measurableSet_shellSet _ _)]
    have hsum : ∀ p ∈ shellGrid r₁ r₂ ρ, ∫ x in closedBall p ρ, g x =
        ∫ x, (closedBall p ρ).indicator g x := fun p _ =>
      (integral_indicator measurableSet_closedBall).symm
    have hint : ∀ p ∈ shellGrid r₁ r₂ ρ, Integrable ((closedBall p ρ).indicator g) := fun p hp =>
      (integrable_indicator_iff measurableSet_closedBall).2 (hgi p (shellGrid_subset hp))
    rw [Finset.sum_congr rfl hsum, ← integral_finsetSum _ hint]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun y _ => hg y) x)
      (integrable_finsetSum _ hint) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ shellSet (r₁ + ρ) (r₂ - ρ)
    · rw [indicator_of_mem hx]
      obtain ⟨q, hq, hxq⟩ := exists_shellGrid_near hρ hx
      calc g x = (closedBall q ρ).indicator g x := (indicator_of_mem hxq g).symm
        _ ≤ ∑ p ∈ shellGrid r₁ r₂ ρ, (closedBall p ρ).indicator g x :=
          Finset.single_le_sum (f := fun p => (closedBall p ρ).indicator g x)
            (fun p _ => indicator_nonneg (fun y _ => hg y) x) hq
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => hg y) x
  refine hle.trans ((Finset.sum_le_card_nsmul _ _ M fun p hp =>
    hball p (shellGrid_subset hp)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_shellGrid_le r₁ r₂ ρ) hM

open Laplacian in
/-- **D2.** `L²` smallness on the shell `r₁ + ρ ≤ |x| ≤ r₂ - ρ` from smallness on one ball at the
outer sphere `|a| = r₂`, for `w` harmonic (locally, a.e.) around every point of `r₁ ≤ |x| ≤ r₂`. -/
theorem setIntegral_shell_sq_le {w : R3 → ℝ} {r₁ r₂ ρ M δ₀ : ℝ} {K : ℕ} (hK : 0 < K)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (hr₁ : 0 < r₁) (hlen : 8 * r₂ ≤ K * ρ)
    (hrep : ∀ x ∈ shellSet r₁ r₂, ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ shellSet r₁ r₂, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    {a : R3} (ha : ‖a‖ = r₂) (h0 : ∫ y in closedBall a ρ, w y ^ 2 ≤ δ₀) :
    ∫ x in shellSet (r₁ + ρ) (r₂ - ρ), w x ^ 2 ≤ ((gridN (r₂ - ρ) ρ + 1) ^ 3 : ℕ) *
      (δ₀ ^ (chainExponent ^ (3 * K)) * M ^ (1 - chainExponent ^ (3 * K))) := by
  refine setIntegral_shell_le_card_mul hρ (by positivity) (fun x => sq_nonneg _) ?_ ?_
  · intro p hp
    obtain ⟨U, hU, -, hae⟩ := hrep p hp
    exact integrableOn_sq_closedBall_of_rep hU.continuous (by linarith) hae
  · intro p hp
    exact shell_chain hK hρ hM hδ₀ hr₁ hlen hrep hbig ha h0 hp

end MathlibExt.Analysis.Scattering.DisjointPatchShellChain3D

#print axioms MathlibExt.Analysis.Scattering.DisjointPatchShellChain3D.setIntegral_shell_sq_le
