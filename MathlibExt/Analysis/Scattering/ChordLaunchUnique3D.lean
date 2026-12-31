/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordNoReentry3D
public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-!
# One chord through each launch (`BR-13c-V2`)

`vecChordTransform` picks, by choice, some unit chord of the shell `r_in ≤ ‖x‖ ≤ R` with both
exits on `S_R` through the launch `(z, v)`. For a `C³` metric with the collar bounds and the
convexity condition at `R`, there is only one: two such chords through the same launch have the
same half-length, pass the launch at the same time and agree in position and velocity. So the
global transform of a launch is the transform over any chord through it.

## Main results

* `phase_eqOn`: uniqueness of geodesic phase curves of a smooth metric on a closed window, from
  any time of the window (Mathlib's `ODE_solution_unique_of_mem_Icc_right/left` with a Lipschitz
  constant of the geodesic field on a compact set).
* `norm_lt_of_interior`: a unit chord is strictly inside `S_R` at interior times.
* `chord_eq`: two chords through one launch are the same chord.
* `vecChordTransform_eq`: `vecChordTransform … (γ t₀) (γ' t₀) = chordTransform … γ γ' T`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordLaunchUnique3D

variable {G : Form3D}

/-- The geodesic field of a smooth metric is Lipschitz on every compact set. -/
lemma exists_lipschitz_geodesicField (hG : SmoothMetric G) {K : Set (E3 × E3)}
    (hK : IsCompact K) : ∃ L, LipschitzOnWith L (geodesicField G (metricDeriv G)) K := by
  have hcd := contDiffOn_geodesicField isOpen_univ hG.smooth.contDiffOn (fun x _ => hG.coercive x)
  have hloc : LocallyLipschitzOn K (geodesicField G (metricDeriv G)) := by
    intro x _
    obtain ⟨L, u, hu, hL⟩ :=
      ((hcd x (by simp)).contDiffAt (by simp [univ_prod_univ])).of_le (by norm_num)
        |>.exists_lipschitzOnWith
    exact ⟨L, u, mem_nhdsWithin_of_mem_nhds hu, hL⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

/-- **Uniqueness of geodesic phase curves of a smooth metric** on a closed window, from any
time of the window. -/
lemma phase_eqOn (hG : SmoothMetric G) {f k : ℝ → E3 × E3} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (geodesicField G (metricDeriv G) (f s)) (Icc a b) s)
    (hk : ∀ s ∈ Icc a b, HasDerivWithinAt k (geodesicField G (metricDeriv G) (k s)) (Icc a b) s)
    (h0 : f t₀ = k t₀) : EqOn f k (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousWithinAt
  have hkc : ContinuousOn k (Icc a b) := fun s hs => (hk s hs).continuousWithinAt
  set K := f '' Icc a b ∪ k '' Icc a b
  have hKc : IsCompact K := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hkc)
  obtain ⟨L, hL⟩ := exists_lipschitz_geodesicField hG hKc
  have hfK : ∀ s ∈ Icc a b, f s ∈ K := fun s hs => Or.inl ⟨s, hs, rfl⟩
  have hkK : ∀ s ∈ Icc a b, k s ∈ K := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have hR : EqOn f k (Icc t₀ b) := by
    have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => geodesicField G (metricDeriv G))
      (s := fun _ => K) (K := L) (fun _ _ => hL) (hfc.mono hsub) (fun s hs => ?_)
      (fun s hs => hfK s (hsub (Ico_subset_Icc_self hs))) (hkc.mono hsub) (fun s hs => ?_)
      (fun s hs => hkK s (hsub (Ico_subset_Icc_self hs))) h0
    · exact (hf s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨(ht₀.1.trans hs.1), hs.2⟩)
    · exact (hk s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨(ht₀.1.trans hs.1), hs.2⟩)
  have hLft : EqOn f k (Icc a t₀) := by
    have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => geodesicField G (metricDeriv G))
      (s := fun _ => K) (K := L) (fun _ _ => hL) (hfc.mono hsub) (fun s hs => ?_)
      (fun s hs => hfK s (hsub (Ioc_subset_Icc_self hs))) (hkc.mono hsub) (fun s hs => ?_)
      (fun s hs => hkK s (hsub (Ioc_subset_Icc_self hs))) h0
    · exact (hf s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht₀.2⟩)
    · exact (hk s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht₀.2⟩)
  intro s hs
  rcases le_total s t₀ with h | h
  · exact hLft ⟨hs.1, h⟩
  · exact hR ⟨h, hs.2⟩

/-- A unit shell geodesic is a geodesic phase curve on its window. -/
lemma phase_of_shell (hG : SmoothMetric G) {γ γ' γ'' : ℝ → E3} {r_in R T : ℝ}
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T) {s : ℝ}
    (hs : s ∈ Icc (-T) T) :
    HasDerivWithinAt (fun t => (γ t, γ' t)) (geodesicField G (metricDeriv G) (γ s, γ' s))
      (Icc (-T) T) s := by
  refine ((hγ.hasDeriv_γ s hs).prodMk (hγ.hasDeriv_γ' s hs)).congr_deriv ?_
  simp only [geodesicField, eq_christoffel_of_koszul (hG.coercive _) (hγ.ode s hs)]

/-- A shifted window of a phase curve. -/
lemma phase_shift {f : ℝ → E3 × E3} {F : E3 × E3 → E3 × E3} {a b c : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (F (f s)) (Icc a b) s) {a' b' : ℝ}
    (ha : a ≤ c + a') (hb : c + b' ≤ b) :
    ∀ s ∈ Icc a' b', HasDerivWithinAt (fun u => f (c + u)) (F (f (c + s))) (Icc a' b') s := by
  intro s hs
  have hs' : c + s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := hf (c + s) hs'
  have h2 : HasDerivWithinAt (fun u : ℝ => c + u) 1 (Icc a' b') s :=
    ((hasDerivAt_id s).const_add c).hasDerivWithinAt
  have := h1.scomp_of_eq (h := fun u => c + u) s h2 (by
    intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩) rfl
  rw [one_smul] at this
  exact this

/-- At an interior time where a unit chord reaches its outer sphere, the radial velocity is `0`
and the chord leaves the closed ball right after, which is impossible: a unit chord of the shell
meets `S_R` only at its two ends. -/
lemma norm_lt_of_interior {γ γ' γ'' : ℝ → E3} {r_in R T c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T) {u : ℝ}
    (hu : u ∈ Ioo (-T) T) : ‖γ u‖ < R := by
  by_contra hcon
  push Not at hcon
  have huI : u ∈ Icc (-T) T := Ioo_subset_Icc_self hu
  have hR : ‖γ u‖ = R := le_antisymm (hγ.in_shell u huI).2 hcon
  -- `‖γ‖²/2` has a local maximum at `u`
  have hmax : IsLocalMax (fun t => ‖γ t‖ ^ 2 / 2) u := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with t ht
    have := (hγ.in_shell t ht).2
    rw [hR]
    have h0 : 0 ≤ ‖γ t‖ := norm_nonneg _
    nlinarith
  have hd : HasDerivAt (fun t => ‖γ t‖ ^ 2 / 2) (inner ℝ (γ u) (γ' u)) u := by
    have h1 := ((hγ.hasDeriv_γ u huI).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).norm_sq.div_const 2
    convert h1 using 1; rw [real_inner_comm]; ring
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hT : T ∈ Icc (-T) T := ⟨by linarith [hγ.hτ], le_rfl⟩
  have hq := norm_sq_chord_ge hc₀ hC hM hconv hg hγ huI hT
  rw [h0, zero_mul, add_zero, hR] at hq
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hTu : 0 < T - u := by linarith [hu.2]
  have hTR := (hγ.in_shell T hT).2
  have h3 : ‖γ T‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTR 2
  nlinarith [mul_pos hκ (pow_pos hTu 2)]

/-- Two unit chords with exits on `S_R` through the same launch at times `t₁`, `t₂`: the second
reaches its forward exit no earlier than the first. -/
lemma fwd_le (hG : SmoothMetric G) {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → E3}
    {r_in R T₁ T₂ t₁ t₂ c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    (h₁ : IsUnitShellGeodesic3D G (metricDeriv G) γ₁ γ₁' γ₁'' r_in R T₁)
    (h₂ : IsUnitShellGeodesic3D G (metricDeriv G) γ₂ γ₂' γ₂'' r_in R T₂)
    (e₂ : ‖γ₂ T₂‖ = R)
    (ht₁ : t₁ ∈ Icc (-T₁) T₁) (ht₂ : t₂ ∈ Icc (-T₂) T₂)
    (hz : γ₁ t₁ = γ₂ t₂) (hv : γ₁' t₁ = γ₂' t₂) : T₁ - t₁ ≤ T₂ - t₂ := by
  by_contra hlt
  push Not at hlt
  have hT₁ := h₁.hτ
  have hT₂ := h₂.hτ
  set b := max (-T₁ - t₁) (-T₂ - t₂)
  set a := T₂ - t₂
  have hb0 : b ≤ 0 := max_le (by linarith [ht₁.1]) (by linarith [ht₂.1])
  have ha0 : 0 ≤ a := by simp only [a]; linarith [ht₂.2]
  have hf := phase_shift (c := t₁) (a' := b) (b' := a) (fun s hs => phase_of_shell hG h₁ hs)
    (by linarith [le_max_left (-T₁ - t₁) (-T₂ - t₂)]) (by simp only [a]; linarith)
  have hk := phase_shift (c := t₂) (a' := b) (b' := a) (fun s hs => phase_of_shell hG h₂ hs)
    (by linarith [le_max_right (-T₁ - t₁) (-T₂ - t₂)]) (by simp only [a]; linarith)
  have heq := phase_eqOn hG ⟨hb0, ha0⟩ hf hk (by simp [hz, hv])
  have hend := congrArg Prod.fst (heq ⟨by linarith, le_rfl⟩)
  simp only [a] at hend
  rw [show t₂ + (T₂ - t₂) = T₂ by ring] at hend
  have hR : ‖γ₁ (t₁ + (T₂ - t₂))‖ = R := by rw [hend, e₂]
  rcases lt_or_eq_of_le (show -T₁ ≤ t₁ + (T₂ - t₂) by linarith [ht₁.1, ht₂.2]) with hi | hi
  · exact (norm_lt_of_interior hc₀ hC hM hconv hg h₁ ⟨hi, by linarith⟩).ne hR
  · -- `t₁ = -T₁` and `t₂ = T₂`: the common point is the backward exit of the first chord and the
    -- forward exit of the second, which need radial velocities of opposite signs
    have ht₁e : t₁ = -T₁ := by linarith [ht₁.1, ht₂.2]
    have ht₂e : t₂ = T₂ := by linarith [ht₁.1, ht₂.2]
    have hA := norm_sq_chord_ge hc₀ hC hM hconv hg h₁ ht₁
      (⟨by linarith, le_rfl⟩ : T₁ ∈ Icc (-T₁) T₁)
    have hB := norm_sq_chord_ge hc₀ hC hM hconv hg h₂ ht₂
      (⟨le_rfl, by linarith⟩ : -T₂ ∈ Icc (-T₂) T₂)
    have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
    have q1 : ‖γ₁ T₁‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h₁.in_shell T₁ ⟨by linarith, le_rfl⟩).2 2
    have q2 : ‖γ₂ (-T₂)‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h₂.in_shell (-T₂) ⟨le_rfl, by linarith⟩).2 2
    have hn2 : ‖γ₂ t₂‖ = R := by rw [ht₂e, e₂]
    rw [hz, hv, hn2, ht₁e] at hA
    rw [hn2, ht₂e] at hB
    rw [ht₂e] at hA
    nlinarith [mul_pos hκ (mul_pos hT₁ hT₁), mul_pos hκ (mul_pos hT₂ hT₂)]

/-- The same for the backward exits. -/
lemma bwd_le (hG : SmoothMetric G) {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → E3}
    {r_in R T₁ T₂ t₁ t₂ c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    (h₁ : IsUnitShellGeodesic3D G (metricDeriv G) γ₁ γ₁' γ₁'' r_in R T₁)
    (h₂ : IsUnitShellGeodesic3D G (metricDeriv G) γ₂ γ₂' γ₂'' r_in R T₂)
    (e₂ : ‖γ₂ (-T₂)‖ = R)
    (ht₁ : t₁ ∈ Icc (-T₁) T₁) (ht₂ : t₂ ∈ Icc (-T₂) T₂)
    (hz : γ₁ t₁ = γ₂ t₂) (hv : γ₁' t₁ = γ₂' t₂) : T₁ + t₁ ≤ T₂ + t₂ := by
  by_contra hlt
  push Not at hlt
  have hT₁ := h₁.hτ
  have hT₂ := h₂.hτ
  set b := -T₂ - t₂
  set a := min (T₁ - t₁) (T₂ - t₂)
  have hb0 : b ≤ 0 := by simp only [b]; linarith [ht₂.1]
  have ha0 : 0 ≤ a := le_min (by linarith [ht₁.2]) (by linarith [ht₂.2])
  have hf := phase_shift (c := t₁) (a' := b) (b' := a) (fun s hs => phase_of_shell hG h₁ hs)
    (by simp only [b]; linarith) (by linarith [min_le_left (T₁ - t₁) (T₂ - t₂)])
  have hk := phase_shift (c := t₂) (a' := b) (b' := a) (fun s hs => phase_of_shell hG h₂ hs)
    (by simp only [b]; linarith) (by linarith [min_le_right (T₁ - t₁) (T₂ - t₂)])
  have heq := phase_eqOn hG ⟨hb0, ha0⟩ hf hk (by simp [hz, hv])
  have hend := congrArg Prod.fst (heq ⟨le_rfl, by linarith⟩)
  simp only [b] at hend
  rw [show t₂ + (-T₂ - t₂) = -T₂ by ring] at hend
  have hR : ‖γ₁ (t₁ + (-T₂ - t₂))‖ = R := by rw [hend, e₂]
  rcases lt_or_eq_of_le (show t₁ + (-T₂ - t₂) ≤ T₁ by linarith [ht₁.2, ht₂.1]) with hi | hi
  · exact (norm_lt_of_interior hc₀ hC hM hconv hg h₁ ⟨by linarith, hi⟩).ne hR
  · have ht₁e : t₁ = T₁ := by linarith [ht₁.2, ht₂.1]
    have ht₂e : t₂ = -T₂ := by linarith [ht₁.2, ht₂.1]
    have hA := norm_sq_chord_ge hc₀ hC hM hconv hg h₁ ht₁
      (⟨le_rfl, by linarith⟩ : -T₁ ∈ Icc (-T₁) T₁)
    have hB := norm_sq_chord_ge hc₀ hC hM hconv hg h₂ ht₂
      (⟨by linarith, le_rfl⟩ : T₂ ∈ Icc (-T₂) T₂)
    have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
    have q1 : ‖γ₁ (-T₁)‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h₁.in_shell (-T₁) ⟨le_rfl, by linarith⟩).2 2
    have q2 : ‖γ₂ T₂‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h₂.in_shell T₂ ⟨by linarith, le_rfl⟩).2 2
    have hn2 : ‖γ₂ t₂‖ = R := by rw [ht₂e, e₂]
    rw [hz, hv, hn2, ht₁e] at hA
    rw [hn2, ht₂e] at hB
    rw [ht₂e] at hA
    nlinarith [mul_pos hκ (mul_pos hT₁ hT₁), mul_pos hκ (mul_pos hT₂ hT₂)]

/-- **Two chords through one launch are the same chord.** Unit chords of the shell with both
exits on `S_R`, through the same point and velocity at `t₁` and `t₂`, have `T₁ = T₂`, `t₁ = t₂`,
and agree in position and velocity on `[-T₁, T₁]`. -/
lemma chord_eq (hG : SmoothMetric G) {γ₁ γ₁' γ₁'' γ₂ γ₂' γ₂'' : ℝ → E3}
    {r_in R T₁ T₂ t₁ t₂ c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    (h₁ : IsUnitShellGeodesic3D G (metricDeriv G) γ₁ γ₁' γ₁'' r_in R T₁)
    (h₂ : IsUnitShellGeodesic3D G (metricDeriv G) γ₂ γ₂' γ₂'' r_in R T₂)
    (e₁ : ‖γ₁ (-T₁)‖ = R) (e₁' : ‖γ₁ T₁‖ = R) (e₂ : ‖γ₂ (-T₂)‖ = R) (e₂' : ‖γ₂ T₂‖ = R)
    (ht₁ : t₁ ∈ Icc (-T₁) T₁) (ht₂ : t₂ ∈ Icc (-T₂) T₂)
    (hz : γ₁ t₁ = γ₂ t₂) (hv : γ₁' t₁ = γ₂' t₂) :
    T₁ = T₂ ∧ t₁ = t₂ ∧ ∀ s ∈ Icc (-T₁) T₁, γ₁ s = γ₂ s ∧ γ₁' s = γ₂' s := by
  have f1 := fwd_le hG hc₀ hC hM hconv hg h₁ h₂ e₂' ht₁ ht₂ hz hv
  have f2 := fwd_le hG hc₀ hC hM hconv hg h₂ h₁ e₁' ht₂ ht₁ hz.symm hv.symm
  have b1 := bwd_le hG hc₀ hC hM hconv hg h₁ h₂ e₂ ht₁ ht₂ hz hv
  have b2 := bwd_le hG hc₀ hC hM hconv hg h₂ h₁ e₁ ht₂ ht₁ hz.symm hv.symm
  have hT : T₁ = T₂ := by linarith
  have ht : t₁ = t₂ := by linarith
  subst hT ht
  refine ⟨rfl, rfl, fun s hs => ?_⟩
  have hf := fun u hu => phase_of_shell hG h₁ (s := u) hu
  have hk := fun u hu => phase_of_shell hG h₂ (s := u) hu
  have := phase_eqOn hG ht₁ hf hk (by simp [hz, hv]) hs
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The global transform of a launch is the transform over any chord through it.** -/
theorem vecChordTransform_eq (hG : SmoothMetric G) (DΦ₂ : Weight) (F : E3 → E3)
    {γ γ' γ'' : ℝ → E3} {r_in R T t₀ c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T)
    (e₁ : ‖γ (-T)‖ = R) (e₁' : ‖γ T‖ = R) (ht₀ : t₀ ∈ Icc (-T) T) :
    vecChordTransform G (metricDeriv G) DΦ₂ r_in R F (γ t₀) (γ' t₀) =
      chordTransform G DΦ₂ F γ γ' T := by
  have hex : ∃ I, IsVecChordTransform G (metricDeriv G) DΦ₂ r_in R F (γ t₀) (γ' t₀) I :=
    ⟨_, γ, γ', γ'', T, t₀, hγ, ht₀, rfl, rfl, e₁, e₁', rfl⟩
  rw [vecChordTransform, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨γ₂, γ₂', γ₂'', T₂, t₂, h₂, ht₂, hz, hv, e₂, e₂', hI⟩ := hex.choose_spec
  obtain ⟨hT, -, hagree⟩ := chord_eq hG hc₀ hC hM hconv hg hγ h₂ e₁ e₁' e₂ e₂' ht₀ ht₂ hz.symm
    hv.symm
  rw [hI, ← hT]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  have hT0 := hγ.hτ
  rw [uIcc_of_le (by linarith)] at hs
  have hm : s - T ∈ Icc (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [(hagree _ hm).1, (hagree _ hm).2]

end MathlibExt.Analysis.Scattering.ChordLaunchUnique3D
