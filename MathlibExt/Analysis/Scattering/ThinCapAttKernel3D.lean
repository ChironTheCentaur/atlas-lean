/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
public import MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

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

section TimeWeight

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The forward weight with a factor along the ray: `W_h(z, ω) A(ω, s)`. -/
noncomputable def fwdTWeight (Wh : E3 → sphere (0 : E3) 1 → ℝ) (A : E3 → ℝ → ℝ)
    (x : E3 × E3 × ℝ) : ℝ :=
  Wh x.1 (dirOf x.2.1) * A x.2.1 x.2.2

/-- The backward weight with a factor along the ray: `W_h(z, -ω) A(-ω, -s)`. -/
noncomputable def bwdTWeight (Wh : E3 → sphere (0 : E3) 1 → ℝ) (A : E3 → ℝ → ℝ)
    (x : E3 × E3 × ℝ) : ℝ :=
  Wh x.1 (dirOf (-x.2.1)) * A (-x.2.1) (-x.2.2)

/-- **The inner integral with a factor along the ray** (`inner_capForm_eq_kernel` with the chord
integrand `A(ω, t) f(exp_z(t u_ω))`): if, for every launch the weight sees, `I ω` is that integral
over `|t| < √(g z ω ω) ρ`, then `∫ W_h(z, ω) I ω dω` is the sum of the forward and backward kernel
integrals of the weights `fwdTWeight`, `bwdTWeight` (and `W_h(z, ·) I` is integrable). -/
theorem inner_eq_kernel_of_timeWeight (hF : IsGeodesicFamily g W C S δ T φ P)
    {ψ : E3 × E3 → E3} {z : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w)
    {Wh : E3 → sphere (0 : E3) 1 → ℝ} {B : ℝ} (hWm : Measurable (Wh z)) (hWb : ∀ z ω, |Wh z ω| ≤ B)
    {A : E3 → ℝ → ℝ} {BA : ℝ} (hAm : Measurable fun x : E3 × ℝ => A x.1 x.2)
    (hAb : ∀ u t, |A u t| ≤ BA)
    {f : E3 → ℝ} (hfm : Measurable f) {m : ℝ} (hfb : ∀ y, |f y| ≤ m)
    (I : sphere (0 : E3) 1 → ℝ)
    (hI : ∀ ω, Wh z ω ≠ 0 → I ω = ∫ t in Ioo (-(√(g z ω ω) * ρ)) (√(g z ω ω) * ρ),
      A ω t * f (expMap g φ (z, t • unitLaunch g z ω))) :
    Integrable (fun ω => Wh z ω * I ω) (volume : Measure E3).toSphere ∧
    ∫ ω : sphere (0 : E3) 1, Wh z ω * I ω ∂(volume : Measure E3).toSphere =
      (∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ (launchWeight g (fwdTWeight Wh A)) ψ (z, y) * f y) +
      ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
        curvedKernel g φ (launchWeight g (bwdTWeight Wh A)) ψ (z, y) * f y := by
  have hz0 : (z, (0 : E3)) ∈ P := (hP 0 (mem_ball_self hρ)).1
  have hcz : IsCoercive (g z) := by
    have h := (hF.C_subset (hF.mem_C hz0 hF.zero_mem)).1
    rw [hF.init _ hz0] at h
    exact hF.coercive z h
  have hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w :=
    fun w hw => (hasFDerivAt_expMap_snd hF (p := (z, w)) (hP w hw).1).differentiableAt
  have hJ := fun w hw => (hP w hw).2.1
  have hinv := fun w hw => (hP w hw).2.2
  classical
  set E : E3 → E3 := (ball (0 : E3) ρ).piecewise (fun w => expMap g φ (z, w)) fun _ => z
  have hEm : Measurable E := ContinuousOn.measurable_piecewise
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt) continuousOn_const
    measurableSet_ball
  have hEb : ∀ w ∈ ball (0 : E3) ρ, E w = expMap g φ (z, w) := fun w hw =>
    piecewise_eq_of_mem _ _ _ hw
  have hsq : ∀ ω : sphere (0 : E3) 1, 0 < √(g z ω ω) := fun ω =>
    sqrt_pos_of_coercive hcz (ω := ω) (by rintro h; simpa [h] using ω.2)
  have hLn : ∀ ω : sphere (0 : E3) 1, ‖unitLaunch g z ω‖ = (√(g z ω ω))⁻¹ := fun ω => by
    rw [unitLaunch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have hmemb : ∀ ω : sphere (0 : E3) 1, ∀ t, |t| < √(g z ω ω) * ρ →
      t • unitLaunch g z ω ∈ ball (0 : E3) ρ := fun ω t ht => by
    rw [mem_ball_zero_iff, norm_smul, hLn, Real.norm_eq_abs, ← div_eq_mul_inv,
      div_lt_iff₀ (hsq ω), mul_comm]
    exact ht
  have hpt : ∀ ω : sphere (0 : E3) 1, Wh z ω * I ω =
        (∫ s in Ioo 0 (√(g z ω ω) * ρ), fwdTWeight Wh A (z, (ω : E3), s) *
          f (expMap g φ (z, s • unitLaunch g z ω))) +
        ∫ s in Ioo 0 (√(g z (sphereNeg ω) (sphereNeg ω)) * ρ),
          bwdTWeight Wh A (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) *
          f (expMap g φ (z, s • unitLaunch g z (sphereNeg ω))) := fun ω => by
    by_cases hW0 : Wh z ω = 0
    · have h1 : ∀ s, fwdTWeight Wh A (z, (ω : E3), s) = 0 := fun s => by
        simp [fwdTWeight, dirOf_coe, hW0]
      have h2 : ∀ s, bwdTWeight Wh A (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) = 0 :=
        fun s => by simp [bwdTWeight, sphereNeg, dirOf_coe, hW0]
      simp [hW0, h1, h2]
    set τ := √(g z ω ω) * ρ
    have hτ0 : 0 ≤ τ := by positivity
    rw [hI ω hW0]
    have h1 : ∫ t in Ioo (-τ) τ, A ω t * f (expMap g φ (z, t • unitLaunch g z ω)) =
        ∫ t in Ioo (-τ) τ, A ω t * f (E (t • unitLaunch g z ω)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [hEb _ (hmemb ω t (abs_lt.2 ht))]
    have hHm : Measurable fun t => A ω t * f (E (t • unitLaunch g z ω)) :=
      (hAm.comp (measurable_const.prodMk measurable_id)).mul
        (hfm.comp (hEm.comp (by fun_prop)))
    have h2 := integral_Ioo_symm_eq (H := fun t => A ω t * f (E (t • unitLaunch g z ω)))
      hHm (m := BA * m) (fun t => by
        rw [abs_mul]
        exact mul_le_mul (hAb _ _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hAb ω 0)))
      hτ0
    beta_reduce at h2
    rw [h1, h2, mul_add, ← integral_const_mul, ← integral_const_mul]
    have hneg : g z (sphereNeg ω) (sphereNeg ω) = g z ω ω := by simp [sphereNeg]
    rw [hneg]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [hEb _ (hmemb ω t (by rw [abs_of_pos ht.1]; exact ht.2))]
      simp [fwdTWeight, dirOf_coe, mul_assoc]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hm : (-t) • unitLaunch g z ω ∈ ball (0 : E3) ρ :=
        hmemb ω (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2)
      rw [hEb _ hm]
      have : (-t) • unitLaunch g z ω = t • unitLaunch g z (sphereNeg ω) := by
        simp [sphereNeg, unitLaunch_neg, neg_smul, smul_neg]
      rw [this]
      simp [bwdTWeight, sphereNeg, dirOf_coe, mul_assoc]
  have hfwm : Measurable fun x : E3 × ℝ => fwdTWeight Wh A (z, x) :=
    (hWm.comp (measurable_dirOf.comp measurable_fst)).mul hAm
  have hbwm : Measurable fun x : E3 × ℝ => bwdTWeight Wh A (z, x) :=
    (hWm.comp (measurable_dirOf.comp measurable_fst.neg)).mul
      (hAm.comp (measurable_fst.neg.prodMk measurable_snd.neg))
  have hfwb : ∀ x, |fwdTWeight Wh A x| ≤ B * BA := fun x => by
    rw [fwdTWeight, abs_mul]
    exact mul_le_mul (hWb _ _) (hAb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hWb z e₀))
  have hbwb : ∀ x, |bwdTWeight Wh A x| ≤ B * BA := fun x => by
    rw [bwdTWeight, abs_mul]
    exact mul_le_mul (hWb _ _) (hAb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hWb z e₀))
  obtain ⟨hI1, hK1⟩ := sheet_eq_kernel (ψ := ψ) hρ.le hd hJ hinv hcz hfwm hfwb hfm hfb
  obtain ⟨hI2, hK2⟩ := sheet_eq_kernel (ψ := ψ) hρ.le hd hJ hinv hcz hbwm hbwb hfm hfb
  have hI2' : Integrable (fun ω : sphere (0 : E3) 1 =>
      ∫ s in Ioo 0 (√(g z (sphereNeg ω) (sphereNeg ω)) * ρ),
      bwdTWeight Wh A (z, ((sphereNeg ω : sphere (0 : E3) 1) : E3), s) *
        f (expMap g φ (z, s • unitLaunch g z (sphereNeg ω)))) (volume : Measure E3).toSphere := by
    have h : MeasurePreserving sphereNegEquiv (volume : Measure E3).toSphere
        (volume : Measure E3).toSphere := measurePreserving_sphereNeg
    exact (h.integrable_comp_emb sphereNegEquiv.measurableEmbedding).2 hI2
  refine ⟨(hI1.add hI2').congr (Eventually.of_forall fun ω => (hpt ω).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hI1 hI2', ← hK1, ← hK2,
    integral_sphereNeg (fun ω => ∫ s in Ioo 0 (√(g z ω ω) * ρ),
      bwdTWeight Wh A (z, (ω : E3), s) * f (expMap g φ (z, s • unitLaunch g z ω)))]

end TimeWeight

section Amp

open MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-- **Products of amplitudes.** If `J₁` has the bounds of `A4` about `1` and `J₂` about `a`, on
`B(x₁, ρ)`, so does `J₁ J₂` about `a`, with constant `C₁(|a| + 2ρC₂) + C₂(1 + 2ρC₁)`. -/
lemma ampBounds_mul {x₁ : E3} {ρ C₁ C₂ a : ℝ} {J₁ J₂ : E3 × E3 → ℝ} (hρ : 0 ≤ ρ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (h₁ : AmpBounds x₁ ρ C₁ 1 J₁) (h₂ : AmpBounds x₁ ρ C₂ a J₂) :
    AmpBounds x₁ ρ (C₁ * (|a| + 2 * ρ * C₂) + C₂ * (1 + 2 * ρ * C₁)) a (fun p => J₁ p * J₂ p) := by
  have hd : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → ‖p.2 - p.1‖ ≤ 2 * ρ :=
    fun p h1 h2 => by
      have := dist_triangle_right p.2 p.1 x₁
      rw [mem_ball] at h1 h2
      rw [← dist_eq_norm]; linarith
  have hb₁ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → |J₁ p| ≤ 1 + 2 * ρ * C₁ :=
    fun p h1 h2 => by
      have h := h₁.sub_le p h1 h2
      have := abs_sub_abs_le_abs_sub (J₁ p) 1
      rw [abs_one] at this
      nlinarith [hd p h1 h2]
  have hb₂ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → |J₂ p| ≤ |a| + 2 * ρ * C₂ :=
    fun p h1 h2 => by
      have h := h₂.sub_le p h1 h2
      have := abs_sub_abs_le_abs_sub (J₂ p) a
      nlinarith [hd p h1 h2]
  refine ⟨fun p h1 h2 hne => (h₁.smooth p h1 h2 hne).mul (h₂.smooth p h1 h2 hne),
    fun p h1 h2 => ?_, fun p h1 h2 hne => ?_⟩
  · have e : J₁ p * J₂ p - a = (J₁ p - 1) * J₂ p + (J₂ p - a) := by ring
    rw [e]
    have k1 := h₁.sub_le p h1 h2
    have k2 := h₂.sub_le p h1 h2
    have k3 := hb₂ p h1 h2
    have hn := norm_nonneg (p.2 - p.1)
    calc |(J₁ p - 1) * J₂ p + (J₂ p - a)| ≤ |J₁ p - 1| * |J₂ p| + |J₂ p - a| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C₁ * ‖p.2 - p.1‖ * (|a| + 2 * ρ * C₂) + C₂ * ‖p.2 - p.1‖ := by
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hρ hC₁) (mul_nonneg hC₂ hn)]
  · have d1 := ((h₁.smooth p h1 h2 hne).differentiableAt one_ne_zero)
    have d2 := ((h₂.smooth p h1 h2 hne).differentiableAt one_ne_zero)
    rw [show (fun p => J₁ p * J₂ p) = J₁ * J₂ from rfl, fderiv_mul d1 d2]
    calc ‖J₁ p • fderiv ℝ J₂ p + J₂ p • fderiv ℝ J₁ p‖
        ≤ |J₁ p| * ‖fderiv ℝ J₂ p‖ + |J₂ p| * ‖fderiv ℝ J₁ p‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 + 2 * ρ * C₁) * C₂ + (|a| + 2 * ρ * C₂) * C₁ := by
          gcongr
          · exact hb₁ p h1 h2
          · exact h₂.deriv_le p h1 h2 hne
          · exact hb₂ p h1 h2
          · exact h₁.deriv_le p h1 h2 hne
      _ = _ := by ring

end Amp

section KernelT

open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D

variable {g : Form3D} {χ : ℝ → ℝ} {x₁ : E3} {d h c₀ : ℝ}

/-- **The forward curved kernel with a ray factor** is `sheetKer` with amplitude
`expJac⁻¹ · A(ψ̂, |ψ|_g)`. -/
theorem kernel_fwdT (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (A : E3 → ℝ → ℝ) (z y : E3) :
    curvedKernel g φ (launchWeight g (fwdTWeight (metricWeight g χ x₁ d h) A)) ψ (z, y) =
      sheetKer χ x₁ d h z (ψ (z, y)) ((expJac g φ (z, ψ (z, y)))⁻¹ *
        A (‖ψ (z, y)‖⁻¹ • ψ (z, y))
          (√(g z (‖ψ (z, y)‖⁻¹ • ψ (z, y)) (‖ψ (z, y)‖⁻¹ • ψ (z, y))) * ‖ψ (z, y)‖)) := by
  simp only [curvedKernel, sheetKer]
  generalize expJac g φ (z, ψ (z, y)) = j
  generalize ψ (z, y) = V
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  have hu : ‖‖V‖⁻¹ • V‖ = 1 := norm_smul_inv_norm hV
  have hne := sqrt_metric_ne_zero hc₀ hlow z hu
  have hw : launchWeight g (fwdTWeight (metricWeight g χ x₁ d h) A) (z, ‖V‖⁻¹ • V, ‖V‖) =
      gaussCut χ (slope x₁ d h z V) *
        A (‖V‖⁻¹ • V) (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖) := by
    simp only [launchWeight, fwdTWeight, hu, inv_one, one_smul, dirOf, unit_mem_sphere hV,
      ↓reduceDIte, metricWeight, capWeight]
    rw [← mul_assoc, mul_div_cancel₀ _ hne, capSlope_eq]
  rw [hw, div_eq_mul_inv, mul_inv]
  ring

/-- **The backward curved kernel with a ray factor** is `sheetKer` with amplitude
`expJac⁻¹ · A(-ψ̂, -|ψ|_g)`, for an even cut-off. -/
theorem kernel_bwdT (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hχ : ∀ l, χ (-l) = χ l) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (A : E3 → ℝ → ℝ)
    (z y : E3) :
    curvedKernel g φ (launchWeight g (bwdTWeight (metricWeight g χ x₁ d h) A)) ψ (z, y) =
      sheetKer χ x₁ d h z (ψ (z, y)) ((expJac g φ (z, ψ (z, y)))⁻¹ *
        A (-(‖ψ (z, y)‖⁻¹ • ψ (z, y)))
          (-(√(g z (‖ψ (z, y)‖⁻¹ • ψ (z, y)) (‖ψ (z, y)‖⁻¹ • ψ (z, y))) * ‖ψ (z, y)‖))) := by
  simp only [curvedKernel, sheetKer]
  generalize expJac g φ (z, ψ (z, y)) = j
  generalize ψ (z, y) = V
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  have hu : ‖‖V‖⁻¹ • V‖ = 1 := norm_smul_inv_norm hV
  have hne := sqrt_metric_ne_zero hc₀ hlow z hu
  have hneg : g z (-(‖V‖⁻¹ • V)) (-(‖V‖⁻¹ • V)) = g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V) := by simp
  have hw : launchWeight g (bwdTWeight (metricWeight g χ x₁ d h) A) (z, ‖V‖⁻¹ • V, ‖V‖) =
      gaussCut χ (slope x₁ d h z V) *
        A (-(‖V‖⁻¹ • V)) (-(√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖)) := by
    simp only [launchWeight, bwdTWeight, hu, inv_one, one_smul, dirOf, neg_unit_mem_sphere hV,
      ↓reduceDIte, metricWeight, capWeight]
    rw [hneg, ← mul_assoc, mul_div_cancel₀ _ hne, inner_neg_right, neg_div, gaussCut_neg hχ,
      capSlope_eq]
  rw [hw, div_eq_mul_inv, mul_inv]
  ring

end KernelT

section VecInner

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The inner integral for `ℝᴺ`-valued data with a matrix factor along the ray.** If, for every
launch the weight sees, the `i`-th component of `V ω` is `∑ⱼ ∫ A i j (ω, t) Fⱼ(exp_z(t u_ω)) dt`
over `|t| < √(g z ω ω) ρ`, then `⟪c, ∫ W_h(z, ω) V ω dω⟫` is the sum over `(i, j)` of `cᵢ` times
the forward and backward kernel integrals of `Fⱼ` with the weights of `A i j`. -/
theorem inner_vec_eq_kernel (hF : IsGeodesicFamily g W C S δ T φ P)
    {ψ : E3 × E3 → E3} {z : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w)
    {Wh : E3 → sphere (0 : E3) 1 → ℝ} {B : ℝ} (hWm : Measurable (Wh z)) (hWb : ∀ z ω, |Wh z ω| ≤ B)
    {N : ℕ} {A : Fin N → Fin N → E3 → ℝ → ℝ} {BA : ℝ}
    (hAm : ∀ i j, Measurable fun x : E3 × ℝ => A i j x.1 x.2) (hAb : ∀ i j u t, |A i j u t| ≤ BA)
    {F : E3 → Vec N} (hFm : ∀ j, Measurable fun y => F y j) {m : ℝ} (hFb : ∀ y j, |F y j| ≤ m)
    (V : sphere (0 : E3) 1 → Vec N)
    (hV : ∀ ω, Wh z ω ≠ 0 → ∀ i, V ω i = ∑ j, ∫ t in Ioo (-(√(g z ω ω) * ρ)) (√(g z ω ω) * ρ),
      A i j ω t * F (expMap g φ (z, t • unitLaunch g z ω)) j) (c : Vec N) :
    inner ℝ c (∫ ω : sphere (0 : E3) 1, Wh z ω • V ω ∂(volume : Measure E3).toSphere) =
      ∑ i, ∑ j, c i *
        ((∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
          curvedKernel g φ (launchWeight g (fwdTWeight Wh (A i j))) ψ (z, y) * F y j) +
        ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ,
          curvedKernel g φ (launchWeight g (bwdTWeight Wh (A i j))) ψ (z, y) * F y j) := by
  set σ := (volume : Measure E3).toSphere
  set I : Fin N → Fin N → sphere (0 : E3) 1 → ℝ := fun i j ω =>
    ∫ t in Ioo (-(√(g z ω ω) * ρ)) (√(g z ω ω) * ρ),
      A i j ω t * F (expMap g φ (z, t • unitLaunch g z ω)) j
  have key := fun i j => inner_eq_kernel_of_timeWeight hF hρ hP hWm hWb (hAm i j) (hAb i j)
    (hFm j) (fun y => hFb y j) (I i j) (fun _ _ => rfl)
  set X : sphere (0 : E3) 1 → Vec N := fun ω => Wh z ω • V ω
  have hXi : ∀ i ω, X ω i = ∑ j, Wh z ω * I i j ω := fun i ω => by
    by_cases h0 : Wh z ω = 0
    · simp [X, h0]
    · simp only [X, PiLp.smul_apply, smul_eq_mul, hV ω h0 i, Finset.mul_sum, I]
  have hXint : ∀ i, Integrable (fun ω => X ω i) σ := fun i => by
    simp only [hXi]
    exact integrable_finsetSum _ fun j _ => (key i j).1
  have hX : Integrable X σ := by
    have h : X = fun ω => ∑ i, X ω i • EuclideanSpace.single i (1 : ℝ) := by
      funext ω; ext k; simp [Pi.single_apply]
    rw [h]
    exact integrable_finsetSum _ fun i _ => (hXint i).smul_const _
  have hcomp : ∀ i, (∫ ω, X ω ∂σ) i = ∫ ω, X ω i ∂σ := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX
    simpa using this.symm
  rw [show (∫ ω : sphere (0 : E3) 1, Wh z ω • V ω ∂σ) = ∫ ω, X ω ∂σ from rfl,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp i, real_inner_eq_re_inner, RCLike.re_to_real, real_inner_comm]
  simp only [inner, star_trivial, RCLike.re_to_real]
  rw [integral_congr_ae (Eventually.of_forall (hXi i)), integral_finsetSum _
    fun j _ => (key i j).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(key i j).2]

end VecInner

section WeightBound

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries` for `Vec N →L[ℝ] Vec N` (inverse continuous at units) is slow to find
/-- **A ball weight and its inverse are bounded** on `B̄(x₁, ρ) × {κ₁ ≤ |v| ≤ κ₂}`, `κ₁ > 0`: a
compact set inside the open set where the weight is continuous and invertible. -/
lemma IsBallWeight.bounded {N : ℕ} {Λ : MWeight N} {x₁ : E3} {ρ : ℝ} (hΛ : IsBallWeight Λ x₁ ρ)
    {κ₁ κ₂ : ℝ} (hκ : 0 < κ₁) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ closedBall x₁ ρ, ∀ v : E3, κ₁ ≤ ‖v‖ → ‖v‖ ≤ κ₂ →
      ‖Λ y v‖ ≤ B ∧ ‖(Λ y v).inverse‖ ≤ B := by
  obtain ⟨U, -, hUm, hcd, hunit⟩ := hΛ.exists_open
  set K : Set (E3 × E3) := closedBall x₁ ρ ×ˢ {v | κ₁ ≤ ‖v‖ ∧ ‖v‖ ≤ κ₂}
  have hKc : IsCompact K := by
    refine (isCompact_closedBall x₁ ρ).prod ?_
    refine (isCompact_closedBall (0 : E3) κ₂).of_isClosed_subset ?_ fun v hv => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hv.2
  have hKU : K ⊆ U := fun q hq => by
    have hv : q.2 ≠ 0 := by
      intro h; have := hq.2.1; rw [h, norm_zero] at this; linarith
    simpa using hUm q.1 hq.1 q.2 hv
  have hc : ContinuousOn (fun q : E3 × E3 => Λ q.1 q.2) K := hcd.continuousOn.mono hKU
  have hci : ContinuousOn (fun q : E3 × E3 => (Λ q.1 q.2).inverse) K := by
    intro q hq
    have hu := hunit q (hKU hq)
    have h := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec, ContinuousLinearMap.ringInverse_eq_inverse] at h
    exact ContinuousAt.comp_continuousWithinAt (f := fun q : E3 × E3 => Λ q.1 q.2) h (hc q hq)
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn hc
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn hci
  refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun y hy v h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hB₁ (y, v) ⟨hy, h1, h2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB₂ (y, v) ⟨hy, h1, h2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

end WeightBound

section SignedEntry

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- The weight ratio along the sheet of sign `σ` (`σ = 1` forward, `σ = -1` backward), as a
function of the launch vector `w`: with `n = |w|_g⁻¹`, `y = exp_z(w)` and `v' = ∂ₛφ(z, w)(1)`,
`W(z, σ n w)⁻¹ W(y, σ n v')`. -/
noncomputable def sRatio {N : ℕ} (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (Λ : MWeight N) (z : E3) (σ : ℝ) (w : E3) : Vec N →L[ℝ] Vec N :=
  (Λ z ((σ * (√(g z w w))⁻¹) • w)).inverse ∘L
    Λ (φ (z, w) 1).1 ((σ * (√(g z w w))⁻¹) • (φ (z, w) 1).2)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries` for `Vec N →L[ℝ] Vec N` (inverse continuous at units) is slow to find
/-- **The signed ratio is continuous where it is defined**, and so is cut off measurably: there is
an open set `G` of launch vectors, containing every nonzero `(z, w) ∈ P` whose two weight arguments
lie over `B̄(x₁, ρ)` with nonzero velocities and whose entry is below `B`, on which the entry is
continuous and below `B`. -/
lemma exists_open_sRatio (hF : IsGeodesicFamily g W C S δ T φ P) {N : ℕ} {Λ : MWeight N}
    {x₁ : E3} {ρ : ℝ} (hΛ : IsBallWeight Λ x₁ ρ) {z : E3} (hz : z ∈ closedBall x₁ ρ) (hzW : z ∈ W)
    {σ : ℝ} (hσ : σ ≠ 0) (i j : Fin N) (B : ℝ) :
    ∃ G : Set E3, IsOpen G ∧ ContinuousOn (fun w => entry (sRatio g φ Λ z σ w) i j) G ∧
      (∀ w ∈ G, |entry (sRatio g φ Λ z σ w) i j| < B) ∧
      ∀ w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρ → (φ (z, w) 1).2 ≠ 0 →
        |entry (sRatio g φ Λ z σ w) i j| < B → w ∈ G := by
  obtain ⟨U, hUo, hUm, hcd, hunit⟩ := hΛ.exists_open
  have hcz : IsCoercive (g z) := hF.coercive z hzW
  set O : Set E3 := {w | w ≠ 0} ∩ (fun w => (z, w)) ⁻¹' P
  have hOo : IsOpen O := isOpen_ne.inter (hF.isOpen_P.preimage (by fun_prop))
  have hflow := contDiffOn_geodesic_flow hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have h1T : (1 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [hF.one_lt], hF.one_lt⟩
  have hφc : ContinuousOn (fun w : E3 => φ (z, w) 1) O := by
    have hm : MapsTo (fun w : E3 => ((z, w), (1 : ℝ))) O (P ×ˢ Ioo (-T) T) :=
      fun w (hw : w ∈ O) => ⟨hw.2, h1T⟩
    exact hflow.continuousOn.comp (by fun_prop) hm
  have hnc : ContinuousOn (fun w : E3 => σ * (√(g z w w))⁻¹) O := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun w (hw : w ∈ O) => ?_)
    exact (sqrt_pos_of_coercive hcz hw.1).ne'
  have hΛc : ContinuousOn (fun q : E3 × E3 => Λ q.1 q.2) U := hcd.continuousOn
  have hΛi : ContinuousOn (fun q : E3 × E3 => (Λ q.1 q.2).inverse) U := by
    intro q hq
    have hu := hunit q hq
    have h := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec, ContinuousLinearMap.ringInverse_eq_inverse] at h
    exact ContinuousAt.comp_continuousWithinAt (f := fun q : E3 × E3 => Λ q.1 q.2) h (hΛc q hq)
  set a : E3 → E3 × E3 := fun w => (z, (σ * (√(g z w w))⁻¹) • w)
  set b : E3 → E3 × E3 := fun w => ((φ (z, w) 1).1, (σ * (√(g z w w))⁻¹) • (φ (z, w) 1).2)
  have hac : ContinuousOn a O := continuousOn_const.prodMk (hnc.smul continuousOn_id)
  have hbc : ContinuousOn b O :=
    (continuous_fst.comp_continuousOn hφc).prodMk (hnc.smul (continuous_snd.comp_continuousOn hφc))
  set O' := O ∩ a ⁻¹' U ∩ b ⁻¹' U
  have hO'o : IsOpen O' := by
    have h1 := hac.isOpen_inter_preimage hOo hUo
    exact (hbc.mono inter_subset_left).isOpen_inter_preimage h1 hUo
  have hec : ContinuousOn (fun w => entry (sRatio g φ Λ z σ w) i j) O' := by
    have hA : ContinuousOn (fun w => (Λ (a w).1 (a w).2).inverse) O' :=
      hΛi.comp (hac.mono fun w hw => hw.1.1) fun w hw => hw.1.2
    have hB : ContinuousOn (fun w => Λ (b w).1 (b w).2) O' :=
      hΛc.comp (hbc.mono fun w hw => hw.1.1) fun w hw => hw.2
    have hcomp : ContinuousOn (fun w => (Λ (a w).1 (a w).2).inverse ∘L Λ (b w).1 (b w).2) O' :=
      hA.clm_comp hB
    have hev : Continuous fun A : Vec N →L[ℝ] Vec N => entry A i j := by
      unfold entry; fun_prop
    exact hev.comp_continuousOn hcomp
  refine ⟨O' ∩ (fun w => |entry (sRatio g φ Λ z σ w) i j|) ⁻¹' Iio B,
    hec.abs.isOpen_inter_preimage hO'o isOpen_Iio, hec.mono inter_subset_left,
    fun w hw => hw.2, fun w hw0 hP hy hv hB => ⟨⟨⟨⟨hw0, hP⟩, ?_⟩, ?_⟩, hB⟩⟩
  · have hn : σ * (√(g z w w))⁻¹ ≠ 0 :=
      mul_ne_zero hσ (inv_ne_zero (sqrt_pos_of_coercive hcz hw0).ne')
    exact hUm z hz _ (smul_ne_zero hn hw0)
  · have hn : σ * (√(g z w w))⁻¹ ≠ 0 :=
      mul_ne_zero hσ (inv_ne_zero (sqrt_pos_of_coercive hcz hw0).ne')
    exact hUm _ hy _ (smul_ne_zero hn hv)

end SignedEntry

section Energy

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **Speed is conserved along the family's geodesics** (for a symmetric metric):
`g(x(s))(v(s), v(s)) = g(z)(w, w)` for `(x(s), v(s)) = φ(z, w)(s)`, `|s| < T`. -/
theorem speed_flow (hF : IsGeodesicFamily g W C S δ T φ P) (hsymm : ∀ x u w, g x u w = g x w u)
    {q : E3 × E3} (hq : q ∈ P) {s : ℝ} (hs : s ∈ Ioo (-T) T) :
    g (φ q s).1 (φ q s).2 (φ q s).2 = g q.1 q.2 q.2 := by
  set E : ℝ → ℝ := fun s => g (φ q s).1 (φ q s).2 (φ q s).2
  have hd : ∀ s ∈ Ioo (-T) T, HasDerivAt E 0 s := fun s hs => by
    have hp := hF.deriv q hq s hs
    have hxW : (φ q s).1 ∈ W := (hF.C_subset (hF.mem_C hq hs)).1
    have hco : IsCoercive (g (φ q s).1) := hF.coercive _ hxW
    have hx : HasDerivAt (fun s => (φ q s).1) (φ q s).2 s := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt s hp
      simpa [geodesicField, Function.comp_def] using this
    have hv : HasDerivAt (fun s => (φ q s).2)
        (christoffel g (metricDeriv g) (φ q s).1 (φ q s).2) s := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt s hp
      simpa [geodesicField, Function.comp_def] using this
    have hgd : HasFDerivAt g (fderiv ℝ g (φ q s).1) (φ q s).1 :=
      ((hF.contDiffOn_g.contDiffAt (hF.isOpen_W.mem_nhds hxW)).differentiableAt
        (by norm_num)).hasFDerivAt
    set x := (φ q s).1
    set v := (φ q s).2
    set Γ := christoffel g (metricDeriv g) x v
    have h0 : HasDerivAt (fun s => g (φ q s).1) (fderiv ℝ g x v) s := by
      have := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := fun s => (φ q s).1) (l := g)
        (l' := fderiv ℝ g x) s hgd hx
      exact this
    have h1 : HasDerivAt (fun s => g (φ q s).1 (φ q s).2) (fderiv ℝ g x v v + g x Γ) s :=
      HasDerivAt.clm_apply (c := fun s => g (φ q s).1) (u := fun s => (φ q s).2) h0 hv
    have h2 : HasDerivAt E ((fderiv ℝ g x v v + g x Γ) v + g x v Γ) s :=
      HasDerivAt.clm_apply (c := fun s => g (φ q s).1 (φ q s).2) (u := fun s => (φ q s).2) h1 hv
    refine h2.congr_deriv ?_
    have hk := christoffel_metricDeriv_spec hco (φ q s).2 (φ q s).2
    simp only [koszulForm, metricDeriv_apply] at hk
    rw [hsymm _ (φ q s).2]
    simp only [add_apply]
    linarith
  have hcont : ContinuousOn E (Ioo (-T) T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := hF.zero_mem
  have := (convex_Ioo (-T) T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := E)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
        (hd s hs).differentiableAt, (hd s hs).hasFDerivAt.fderiv]
      ext; simp) hs h0
  simpa [E, hF.init q hq] using this

end Energy

section KernelIntegrable

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3}

/-- **The curved kernel integrand is integrable on `exp_z(B_ρ)`** for a bounded measurable weight
and a bounded measurable `f`: after the change of variables it is `k(w)/|w|²` with `k` bounded. -/
theorem integrableOn_curvedKernel {Wk : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3}
    {f : E3 → ℝ} {z : E3} {ρ B m : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (z, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (z, expMap g φ (z, w)) = w)
    (hWm : Measurable Wk) (hWb : ∀ x, |Wk x| ≤ B) (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ m) :
    IntegrableOn (fun y => curvedKernel g φ Wk ψ (z, y) * f y)
      ((fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ) := by
  set e : E3 → E3 := fun w => expMap g φ (z, w)
  set k : E3 → ℝ := fun w => Wk (z, ‖w‖⁻¹ • w, ‖w‖) * f (e w)
  have hcont : ContinuousOn e (ball (0 : E3) ρ) := fun w hw =>
    (hd w hw).continuousAt.continuousWithinAt
  have hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)) := by
    have h1 : Measurable fun w : E3 => Wk (z, ‖w‖⁻¹ • w, ‖w‖) := hWm.comp (by fun_prop)
    have h2 : AEMeasurable (fun w => f (e w)) (volume.restrict (ball (0 : E3) ρ)) :=
      hfm.comp_aemeasurable (hcont.aemeasurable measurableSet_ball)
    exact (h1.aemeasurable.mul h2).aestronglyMeasurable
  have hkb : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ B * m := fun w _ => by
    rw [abs_mul]
    exact mul_le_mul (hWb _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hWb 0))
  have hrad : IntegrableOn (fun w : E3 => B * m * (‖w‖ ^ 2)⁻¹) (ball (0 : E3) ρ) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => B * m * (r ^ 2)⁻¹)]
    refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) ρ) (C := B * m)
      measure_Ioo_lt_top.ne).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    have : t ≠ 0 := ht.1.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hint : IntegrableOn (fun w => k w / ‖w‖ ^ 2) (ball (0 : E3) ρ) := by
    simp only [div_eq_mul_inv]
    refine hrad.mono' (hk.mul
      (by fun_prop : Measurable fun w : E3 => (‖w‖ ^ 2)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖w‖))]
    exact mul_le_mul_of_nonneg_right (hkb w hw) (inv_nonneg.2 (sq_nonneg ‖w‖))
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
    (fun w hw => (hd w hw).hasFDerivAt.hasFDerivWithinAt) (fun w hw w' hw' h => by
      rw [← hinv w hw, ← hinv w' hw']; exact congrArg (fun y => ψ (z, y)) h)]
  refine hint.congr_fun (fun w hw => ?_) measurableSet_ball
  have hJw : (fderiv ℝ e w).det = expJac g φ (z, w) := rfl
  have hJ0 := hJ w hw
  simp only
  rw [hJw, abs_of_pos hJ0, smul_eq_mul, curvedKernel]
  simp only [e, hinv w hw]
  by_cases hw0 : w = 0
  · simp [k, hw0]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    simp only [k, e]
    field_simp

end KernelIntegrable

section RayFactor

open Classical in
/-- The ray factor of two cut sheets: at launch direction `u` and time `t`, the forward entry
`e₊` at the launch vector `t L(u)` for `t > 0`, the backward entry `e₋` for `t ≤ 0`, each cut off
to its open set. -/
noncomputable def rayFactor (L : E3 → E3) (Gp Gm : Set E3) (ep em : E3 → ℝ) (u : E3) (t : ℝ) :
    ℝ :=
  if 0 < t then Gp.indicator ep (t • L u) else Gm.indicator em (t • L u)

lemma measurable_indicator_of_continuousOn {G : Set E3} (hG : IsOpen G) {e : E3 → ℝ}
    (he : ContinuousOn e G) : Measurable (G.indicator e) := by
  classical
  have := ContinuousOn.measurable_piecewise (s := G) he continuousOn_const hG.measurableSet
    (g := fun _ => (0 : ℝ))
  have h : G.indicator e = G.piecewise e fun _ => (0 : ℝ) := by
    funext w; by_cases hw : w ∈ G <;> simp [hw]
  rw [h]; exact this

lemma measurable_rayFactor {L : E3 → E3} (hL : Measurable L) {Gp Gm : Set E3} (hGp : IsOpen Gp)
    (hGm : IsOpen Gm) {ep em : E3 → ℝ} (hep : ContinuousOn ep Gp) (hem : ContinuousOn em Gm) :
    Measurable fun x : E3 × ℝ => rayFactor L Gp Gm ep em x.1 x.2 := by
  classical
  have hv : Measurable fun x : E3 × ℝ => x.2 • L x.1 := measurable_snd.smul (hL.comp measurable_fst)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_indicator_of_continuousOn hGp hep).comp hv)
    ((measurable_indicator_of_continuousOn hGm hem).comp hv)

lemma abs_rayFactor_le {L : E3 → E3} {Gp Gm : Set E3} {ep em : E3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hep : ∀ w ∈ Gp, |ep w| < B) (hem : ∀ w ∈ Gm, |em w| < B) (u : E3) (t : ℝ) :
    |rayFactor L Gp Gm ep em u t| ≤ B := by
  classical
  unfold rayFactor
  split_ifs
  · by_cases h : t • L u ∈ Gp
    · rw [indicator_of_mem h]; exact (hep _ h).le
    · rw [indicator_of_notMem h, abs_zero]; exact hB
  · by_cases h : t • L u ∈ Gm
    · rw [indicator_of_mem h]; exact (hem _ h).le
    · rw [indicator_of_notMem h, abs_zero]; exact hB

end RayFactor

section Helpers

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-- Components of a linear map of `ℝᴺ` through its entries. -/
lemma apply_eq_sum_entry {N : ℕ} (A : Vec N →L[ℝ] Vec N) (x : Vec N) (i : Fin N) :
    A x i = ∑ j, entry A i j * x j := by
  have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp [entry, EuclideanSpace.inner_single_left, mul_comm]

lemma sheetKer_add (χ : ℝ → ℝ) (x₁ : E3) (d h : ℝ) (z V : E3) (a b : ℝ) :
    sheetKer χ x₁ d h z V a + sheetKer χ x₁ d h z V b = sheetKer χ x₁ d h z V (a + b) := by
  simp only [sheetKer]; ring

lemma sheetKer_mul (χ : ℝ → ℝ) (x₁ : E3) (d h : ℝ) (z V : E3) (c a : ℝ) :
    c * sheetKer χ x₁ d h z V a = sheetKer χ x₁ d h z V (c * a) := by
  simp only [sheetKer]; ring

lemma sheetKer_zero_left (χ : ℝ → ℝ) (x₁ : E3) (d h : ℝ) (z : E3) (a : ℝ) :
    sheetKer χ x₁ d h z 0 a = 0 := by
  simp [sheetKer]

/-- The sign that makes `σ |t u|_g⁻¹ = t⁻¹` for a `g`-unit `u`. -/
lemma sign_mul_inv_sqrt {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {u : E3} (hu : B u u = 1) {t : ℝ} (ht : t ≠ 0) :
    (if 0 < t then (1 : ℝ) else -1) * (√(B (t • u) (t • u)))⁻¹ = t⁻¹ := by
  have : B (t • u) (t • u) = t ^ 2 := by simp [hu, sq]
  rw [this, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · rw [abs_of_pos h, one_mul]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ht), inv_neg, neg_one_mul, neg_neg]

end Helpers

end MathlibExt.Analysis.Scattering.ThinCapAttKernel3D
