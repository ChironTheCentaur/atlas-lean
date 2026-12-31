/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# The weighted cap form as a kernel form (`BR-13n`, piece `WA3`): chord velocities

A shell chord is the exponential map near its launch (`shellGeodesic_eq_expMap`); here its
velocity is too: `t • γ'(t) = ∂ₛφ(z, t v)(1)`, the arrival velocity at time `1` of the geodesic
launched with `t v`. This is what turns a weight `W(γ t, γ' t)` along the chord into a function
of the end point `y = exp_z(t v)` on each sheet.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The velocity of a shell chord near its launch.** Under the hypotheses of
`shellGeodesic_eq_expMap`, `t • γ'(t) = ∂ₛφ(z, t v)(1)` for `|t| < τ`. -/
theorem shellGeodesic_vel_eq (hF : IsGeodesicFamily g W C S δ T φ P) {γ γ' γ'' : ℝ → E3}
    {r₀ R a b : ℝ} (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a)
    (hτb : τ ≤ b) (hτv : τ * ‖v‖ ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    t • γ' t = (φ (z, t • v) 1).2 := by
  have htτ : |t| < τ := abs_lt.2 ht
  obtain ⟨τ', htτ', hτ'τ⟩ := exists_between htτ
  have hτ'0 : 0 < τ' := (abs_nonneg t).trans_lt htτ'
  set q : E3 × E3 := (z, τ' • v)
  have hq : q ∈ P := hP _ (by
    rw [mem_ball_zero_iff]; exact norm_smul_lt_of_le hτ'0.le hτ'τ hρ hτv)
  have hT1 : (1 : ℝ) < T := hF.one_lt
  have hcs : ∀ s ∈ Icc (-τ') τ', τ'⁻¹ * s ∈ Ioo (-T) T := fun s hs => by
    have h1 : |τ'⁻¹ * s| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hτ'0, inv_mul_le_iff₀ hτ'0, mul_one]; exact abs_le.2 hs
    exact abs_lt.1 (h1.trans_lt hT1)
  set k : ℝ → E3 × E3 := fun s => scaleVel τ'⁻¹ (φ q (τ'⁻¹ * s))
  set f : ℝ → E3 × E3 := fun s => (γ s, γ' s)
  have hab : ∀ s ∈ Icc (-τ') τ', s ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfk := geodesic_eqOn hF (f := f) (k := k) (b := τ')
    (fun s hs => by
      have hsab := hab s hs
      have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds hsab.1 hsab.2
      have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hsab
      have hsh := hγ.in_shell s hsI
      have hco : IsCoercive (g (γ s)) := hF.coercive _ (hshell hsh)
      have h1 := (hγ.hasDeriv_γ s hsI).hasDerivAt hn
      have h2 := (hγ.hasDeriv_γ' s hsI).hasDerivAt hn
      refine ⟨(h1.prodMk h2).congr_deriv ?_, hshell hsh⟩
      simp only [geodesicField, f, eq_christoffel_of_koszul hco (hγ.ode s hsI)])
    (fun s hs => ⟨hasDerivAt_scaleVel_flow hF hq _ (hcs s hs), by
      simpa [k, scaleVel_apply] using (hF.C_subset (hF.mem_C hq (hcs s hs))).1⟩)
    (by simp [f, k, h0, h0', hF.init _ hq, scaleVel_apply, q, smul_smul,
      inv_mul_cancel₀ hτ'0.ne'])
    hτ'0
  have htI : t ∈ Ioo (-τ') τ' := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := congrArg Prod.snd (hfk htI)
  simp only [f, k, scaleVel_apply] at h
  have htv : (z, t • v) ∈ P := hP (t • v) (by
    rw [mem_ball_zero_iff, norm_smul]
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hρ
    · exact (mul_lt_mul_of_pos_right htτ h).trans_le hτv)
  have hcv : (τ'⁻¹ * t) • (τ' • v) = t • v := by
    rw [smul_smul]; congr 1; field_simp
  have hfs := flow_smul hF hq (c := τ'⁻¹ * t) (by rw [hcv]; exact htv)
    ⟨by linarith [hT1], hT1⟩ (by rw [mul_one]; exact hcs t (Ioo_subset_Icc_self htI))
  rw [hcv, mul_one] at hfs
  rw [hfs, scaleVel_apply, h, smul_smul, mul_comm]

section WChord

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M K a b : ℝ}

/-- **The weighted chord integral does not depend on a choice** (`chordIntegral_eq` with a
weight): on a chord of the shell with both ends on `S_R`, `wChordIntegral` is the normalised
weighted integral along that chord. -/
theorem wChordIntegral_eq {N : ℕ} (W : MWeight N) (F : E3 → Vec N) (hR : 0 < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (ha : a < 0)
    (hb : 0 < b) (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R) :
    wChordIntegral g Dg r₀ R W F (γ 0) (γ' 0) =
      ∫ t in a..b, (W (γ 0) (γ' 0)).inverse (W (γ t) (γ' t) (F (γ t))) := by
  have hex : ∃ I, IsWChordIntegral g Dg r₀ R W F (γ 0) (γ' 0) I :=
    ⟨_, γ, γ', γ'', a, b, ha, hb, h, rfl, rfl, hγa, hγb, rfl⟩
  rw [wChordIntegral, dite_eq_left hex]
  obtain ⟨β, β', β'', a', b', ha', hb', hβ, h0, h1, hβa, hβb, hI⟩ := hex.choose_spec
  rw [hI]
  have key : ∀ t ∈ Icc (max a a') (min b b'), β t = γ t ∧ β' t = γ' t := fun t ht => by
    have hc : (0 : ℝ) ∈ Icc (max a a') (min b b') :=
      ⟨(max_lt ha ha').le, (lt_min hb hb').le⟩
    exact ShellGeodesicOn.unique hR hc₀ hM hK0 hg hK
      (hβ.mono (le_max_right _ _) (min_le_right _ _))
      (h.mono (le_max_left _ _) (min_le_left _ _)) hc h0 h1 ht
  have inβ := fun {s} (hs : s ∈ Ioo a' b') => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg hβ hs
  have inγ := fun {s} (hs : s ∈ Ioo a b) => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg h hs
  have hb2 : b = b' := by
    rcases lt_trichotomy b b' with h2 | h2 | h2
    · have h3 := (key b ⟨max_le (by linarith) (by linarith), by rw [min_eq_left h2.le]⟩).1
      have h4 := inβ (s := b) ⟨by linarith, h2⟩
      rw [h3, hγb] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := (key b' ⟨max_le (by linarith) (by linarith), by rw [min_eq_right h2.le]⟩).1
      have h4 := inγ (s := b') ⟨by linarith, h2⟩
      rw [← h3, hβb] at h4; exact absurd h4 (lt_irrefl _)
  have ha2 : a = a' := by
    rcases lt_trichotomy a a' with h2 | h2 | h2
    · have h3 := (key a' ⟨by rw [max_eq_right h2.le], le_min (by linarith) (by linarith)⟩).1
      have h4 := inγ (s := a') ⟨h2, by linarith⟩
      rw [← h3, hβa] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := (key a ⟨by rw [max_eq_left h2.le], le_min (by linarith) (by linarith)⟩).1
      have h4 := inβ (s := a) ⟨h2, by linarith⟩
      rw [h3, hγa] at h4; exact absurd h4 (lt_irrefl _)
  subst hb2 ha2
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  have hk := key t (by simpa using ht)
  simp only [hk.1, hk.2]

end WChord

section WChordExp

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

variable {g : Form3D} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

open Classical in
/-- The velocity at time `t` of the geodesic launched at `z` with velocity `v`, read off the
family: `v` at `t = 0`, else `t⁻¹ • ∂ₛφ(z, t v)(1)`. -/
noncomputable def chordVel (φ : E3 × E3 → ℝ → E3 × E3) (z v : E3) (t : ℝ) : E3 :=
  if t = 0 then v else t⁻¹ • (φ (z, t • v) 1).2

/-- **The weighted chord integral is a local ray integral** when the chord does not come back
(`chordIntegral_eq_integral_expMap` with a weight): positions and velocities along the chord are
read off the family. -/
theorem wChordIntegral_eq_integral_expMap (hF : IsGeodesicFamily g W C S δ T φ P) {N : ℕ}
    (Λ : MWeight N) (F : E3 → Vec N)
    {γ γ' γ'' : ℝ → E3} {r₀ R a b c₀ C' M K : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a)
    (hτb : τ ≤ b) (hτv : τ * ‖v‖ ≤ ρ) (hNR : ∀ t ∈ Icc a b, τ ≤ |t| → F (γ t) = 0) :
    wChordIntegral g (metricDeriv g) r₀ R Λ F z v =
      ∫ t in Ioo (-τ) τ, (Λ z v).inverse
        (Λ (expMap g φ (z, t • v)) (chordVel φ z v t) (F (expMap g φ (z, t • v)))) := by
  have hsh := fun {t : ℝ} (ht : t ∈ Ioo (-τ) τ) =>
    shellGeodesic_eq_expMap hF hγ hshell h0 h0' hρ hP hτa hτb hτv ht
  have hvel : ∀ {t : ℝ}, t ∈ Ioo (-τ) τ → γ' t = chordVel φ z v t := fun {t} ht => by
    by_cases ht0 : t = 0
    · simp [chordVel, ht0, h0']
    · have h := shellGeodesic_vel_eq hF hγ hshell h0 h0' hρ hP hτa hτb hτv ht
      simp only [chordVel, ht0, ite_false, ← h, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  subst h0 h0'
  rw [wChordIntegral_eq Λ F hR hc₀ hC hM hK0 hconv hg hK hγ ha hb hγa hγb,
    intervalIntegral.integral_of_le (by linarith)]
  have hcongr : ∫ t in Ioc a b, (Λ (γ 0) (γ' 0)).inverse (Λ (γ t) (γ' t) (F (γ t))) =
      ∫ t in Ioc a b, (Ioo (-τ) τ).indicator (fun t => (Λ (γ 0) (γ' 0)).inverse
        (Λ (expMap g φ (γ 0, t • γ' 0)) (chordVel φ (γ 0) (γ' 0) t)
          (F (expMap g φ (γ 0, t • γ' 0))))) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    by_cases htτ : t ∈ Ioo (-τ) τ
    · rw [indicator_of_mem htτ, ← hsh htτ, ← hvel htτ]
    · rw [indicator_of_notMem htτ, hNR t (Ioc_subset_Icc_self ht) ?_, map_zero, map_zero]
      by_contra hlt
      exact htτ (abs_lt.1 (not_le.1 hlt))
  rw [hcongr, setIntegral_indicator measurableSet_Ioo]
  have hset : Ioc a b ∩ Ioo (-τ) τ = Ioo (-τ) τ := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [hset]

end WChordExp

end MathlibExt.Analysis.Scattering.ThinCapAttKernel3D
