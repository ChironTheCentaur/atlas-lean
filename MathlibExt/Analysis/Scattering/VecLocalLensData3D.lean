/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellLensDataExtend3D
public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
public import MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
public import MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

/-!
# Lens data near one point of the sphere, chord by chord

For the boundary-patch form of conformal rigidity, the data are the lens data of the chords of
`S_R` that lie in a closed set `B` (a closed ball about a point of `S_R`):
`LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R B`.

* `chordLensData_extend_of_convex`: #1638's extension to `S_{R'}`, for one chord. A `g₁`-chord of
  the shell up to `R'` whose points with `‖·‖ < R` lie in `B` has `g₂` lens data. Its middle piece
  inside `B_R` is a chord of `S_R` that lies in `B` (strictly inside `S_R` it is in `B` by
  hypothesis, and its ends are limits of those points), so the local data apply to it.
* `chordTransform_grad_eq_zero_of_chord`: #1579's `chordTransform_grad_eq_zero`, with the lens
  data of the one chord in place of the lens data of all chords. The proof is #1579's.
* `chordTransform_grad_eq_zero_local`: the two together.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D convexConst koszul_bound uniqueDiff_ball
    shell_subset_ball)
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ShellLensDataExtend3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D (metricDeriv)

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecLocalLensData3D

/-- **Lens data on the chords of `S_R` that lie in `B`.** -/
def LocalShellLensData (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (B : Set E3) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R → (∀ t ∈ Icc (-T) T, γ t ∈ B) →
    ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀ R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T

/-- The full lens data are local lens data on every set. -/
theorem LocalShellLensData.of_same {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R : ℝ} (h : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (B : Set E3) :
    LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R B :=
  fun γ γ' γ'' T hγ h1 h2 _ => h γ γ' γ'' T hγ h1 h2

/-- **Where the metrics agree, the local data hold.** If `g₂ = g₁` and `Dg₂ = Dg₁` on `B`, every
chord of `S_R` lying in `B` is its own `g₂`-chord. -/
theorem LocalShellLensData.of_eqOn {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R : ℝ} {B : Set E3} (hg : ∀ x ∈ B, g₂ x = g₁ x) (hDg : ∀ x ∈ B, Dg₂ x = Dg₁ x) :
    LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R B := by
  intro γ γ' γ'' T hγ _ _ hB
  refine ⟨γ, γ', γ'', ⟨hγ.hτ, hγ.in_shell, hγ.hasDeriv_γ, hγ.hasDeriv_γ', fun t ht w => ?_,
    fun t ht => ?_⟩, rfl, rfl, rfl, rfl⟩
  · have h := hγ.ode t ht w
    simp only [koszulForm] at h ⊢
    rw [hg _ (hB t ht), hDg _ (hB t ht)]
    exact h
  · rw [hg _ (hB t ht)]
    exact hγ.unit t ht

/-- **A conformal factor that vanishes near `B` leaves the local data unchanged**, whatever it is
elsewhere: `f = 0` on an open set `U ⊇ B` gives the local data of `g₁` and `e^{2f} g₁` on `B`. -/
theorem LocalShellLensData.of_conformal {f : E3 → ℝ} {g₁ : Form3D} {r₀ R : ℝ} {B U : Set E3}
    (hU : IsOpen U) (hBU : B ⊆ U) (hfU : ∀ x ∈ U, f x = 0) :
    LocalShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R B := by
  have heq : ∀ x ∈ U, conformalChange f g₁ x = g₁ x := fun x hx => by
    simp [conformalChange, hfU x hx]
  refine LocalShellLensData.of_eqOn (fun x hx => heq x (hBU hx)) fun x hx => ?_
  have hev : conformalChange f g₁ =ᶠ[𝓝 x] g₁ :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds (hBU hx)) fun y hy => heq y hy
  funext a b
  simp only [metricDeriv, hev.fderiv_eq]

/-- A geodesic of the shell `r₀ ≤ ‖x‖ ≤ R` on `[a, b]` whose points with `‖·‖ < R` lie in a closed
set `B` lies in `B`: strictly between its ends it is in `‖·‖ < R` (the parabola bound). -/
theorem mid_mem {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ} {B : Set E3}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hB : IsClosed B) {γ γ' γ'' : ℝ → E3} {a b : ℝ}
    (hγ : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (hab : a < b)
    (hin : ∀ t ∈ Icc a b, ‖γ t‖ < R → γ t ∈ B) : ∀ t ∈ Icc a b, γ t ∈ B := by
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hQ := shell_normSq_above hc₀ hC hM hR hconv hg hγ
  have hle : ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := fun t ht => (hγ.in_shell t ht).2
  have hIoo : γ '' Ioo a b ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    exact hin t (Ioo_subset_Icc_self ht)
      (VecThinCapTransfer3D.norm_lt_of_mem_Ioo hκ hQ hle ht)
  have hc : ContinuousOn γ (Icc a b) := HasDerivWithinAt.continuousOn hγ.hasDeriv_γ
  rw [← closure_Ioo hab.ne] at hc
  intro t ht
  rw [← closure_Ioo hab.ne] at ht
  exact hB.closure_subset_iff.2 hIoo (hc.image_closure ⟨t, ht, rfl⟩)

theorem chordLensData_extend_of_convex {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' c₀ C M : ℝ} {B : Set E3} (hRR' : R < R')
    (hg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → g₂ x = g₁ x)
    (hDg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → Dg₂ x = Dg₁ x)
    (hconv : ShellsConvex g₁ Dg₁ R R')
    (hnd : ∀ x : E3, ‖x‖ = R → ∀ a : E3, (∀ w, g₁ x a w = 0) → a = 0)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hgR : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hconvR : 3 / (2 * c₀) * M * R < 1)
    (hB : IsClosed B) (h : LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R B)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R' T)
    (hm : ‖γ (-T)‖ = R') (hp : ‖γ T‖ = R') (hγB : ∀ t ∈ Icc (-T) T, ‖γ t‖ < R → γ t ∈ B) :
    ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀ R' T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T := by
  have hT := hγ.hτ
  have hG := ofUnit hγ
  have hodeT : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → ∀ v a w : E3,
      g₂ x a w + koszulForm Dg₂ x v w = g₁ x a w + koszulForm Dg₁ x v w := by
    intro x h1 h2 v a w
    simp only [koszulForm, hg x h1 h2, hDg x h1 h2]
  by_cases hin : ∃ t ∈ Icc (-T) T, ‖γ t‖ < R
  swap
  · -- `γ` never enters the open ball: it is a `g₂` geodesic itself
    push Not at hin
    refine ⟨γ, γ', γ'', ⟨hT, hγ.in_shell, hγ.hasDeriv_γ, hγ.hasDeriv_γ', fun t ht w => ?_,
      fun t ht => ?_⟩, rfl, rfl, rfl, rfl⟩
    · rw [hodeT _ (hin t ht) (hγ.in_shell t ht).2]
      exact hγ.ode t ht w
    · rw [hg _ (hin t ht) (hγ.in_shell t ht).2]
      exact hγ.unit t ht
  obtain ⟨t₀, ht₀, hlt₀⟩ := hin
  have hcont : ContinuousOn (fun t => ‖γ t‖) (Icc (-T) T) :=
    (HasDerivWithinAt.continuousOn hγ.hasDeriv_γ).norm
  obtain ⟨t₁, t₂, hT1, h12, hT2, hn1, hn2, hout⟩ :=
    exists_entry_exit hcont hm hp hRR' ht₀ hlt₀
  have hI1 : t₁ ∈ Icc (-T) T := ⟨hT1.le, (h12.trans hT2).le⟩
  have hI2 : t₂ ∈ Icc (-T) T := ⟨(hT1.trans h12).le, hT2.le⟩
  -- the middle piece is a geodesic of the small shell
  have hmid : ∀ t ∈ Icc t₁ t₂, ‖γ t‖ ≤ R := fun t ht =>
    norm_le_of_ends hconv hG hT1.le hT2.le hn1.le hn2.le ht
  have hGm : ShellGeodesicOn g₁ Dg₁ γ γ' γ'' r₀ R t₁ t₂ := by
    have h' := hG.mono hT1.le hT2.le
    exact ⟨fun t ht => ⟨(h'.in_shell t ht).1, hmid t ht⟩, h'.hasDeriv_γ, h'.hasDeriv_γ',
      h'.ode, h'.unit⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (t₁ + t₂) / 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = (t₂ - t₁) / 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτd]; linarith
  have hc1 : -τ + c = t₁ := by rw [hτd, hc]; ring
  have hc2 : τ + c = t₂ := by rw [hτd, hc]; ring
  have hs1 : t₁ + -c = -τ := by linarith
  have hs2 : t₂ + -c = τ := by linarith
  have hsh := (hGm.shift c hc1 hc2).toUnit hτ
  obtain ⟨η, η', η'', hη, e1, e1', e2, e2'⟩ :=
    h _ _ _ τ hsh (by simp only [hc1, hn1]) (by simp only [hc2, hn2]) fun t ht => by
      have hmB := mid_mem hc₀ hC hM hR hgR hconvR hB hGm h12
        (fun s hs hsR => hγB s ⟨hT1.le.trans hs.1, hs.2.trans hT2.le⟩ hsR)
      exact hmB _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [hc1, hc2] at e1 e1' e2 e2'
  have hηs := (ofUnit hη).shift (-c) hs1 hs2
  -- the accelerations agree at the junctions
  have hjunc : ∀ s σ, s ∈ Icc (-T) T → ‖γ s‖ = R → σ ∈ Icc (-τ) τ → γ s = η σ →
      γ' s = η' σ → η'' σ = γ'' s := by
    intro s σ hs hsR hσ ex ev
    have hA := hη.ode σ hσ
    have hB := hγ.ode s hs
    rw [← ex, ← ev] at hA
    have key : ∀ w, g₁ (γ s) (η'' σ - γ'' s) w = 0 := by
      intro w
      have h1 := hA w
      rw [hodeT _ hsR.ge (by rw [hsR]; exact hRR'.le)] at h1
      rw [map_sub, sub_apply]
      linarith [hB w]
    exact sub_eq_zero.1 (hnd _ hsR _ key)
  have dd1 := hjunc t₁ (-τ) hI1 hn1 ⟨le_rfl, by linarith⟩ e1 e1'
  have dd2 := hjunc t₂ τ hI2 hn2 ⟨by linarith, le_rfl⟩ e2 e2'
  -- the glued curve
  obtain ⟨F, hF⟩ : ∃ F : ℝ → E3, F = fun t => if t ∈ Icc t₁ t₂ then η (t + -c) else γ t :=
    ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → E3,
      F' = fun t => if t ∈ Icc t₁ t₂ then η' (t + -c) else γ' t := ⟨_, rfl⟩
  obtain ⟨F'', hF''⟩ : ∃ F'' : ℝ → E3,
      F'' = fun t => if t ∈ Icc t₁ t₂ then η'' (t + -c) else γ'' t := ⟨_, rfl⟩
  have hin' : ∀ s ∈ Icc t₁ t₂, (F s = η (s + -c) ∧ F' s = η' (s + -c)) ∧
      F'' s = η'' (s + -c) := fun s hs => by
    simp only [hF, hF', hF'', hs, ↓reduceIte, and_self]
  have hout' : ∀ s, s ∉ Ioo t₁ t₂ → (F s = γ s ∧ F' s = γ' s) ∧ F'' s = γ'' s := by
    intro s hs'
    by_cases hs : s ∈ Icc t₁ t₂
    · have hst : s = t₁ ∨ s = t₂ := by
        by_contra hne
        push Not at hne
        exact hs' ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
      simp only [hF, hF', hF'', hs, ↓reduceIte]
      rcases hst with rfl | rfl
      · rw [hs1]; exact ⟨⟨e1.symm, e1'.symm⟩, dd1⟩
      · rw [hs2]; exact ⟨⟨e2.symm, e2'.symm⟩, dd2⟩
    · simp only [hF, hF', hF'', hs, ↓reduceIte, and_self]
  have hoff : ∀ t ∈ Icc (-T) T, t ∉ Icc t₁ t₂ → R < ‖γ t‖ := by
    intro t ht hn
    refine hout t ht ?_
    by_contra hcon
    push Not at hcon
    exact hn ⟨hcon.1, hcon.2⟩
  have hnT : -T ∉ Icc t₁ t₂ := fun h' => absurd h'.1 (not_le.2 hT1)
  have hpT : T ∉ Icc t₁ t₂ := fun h' => absurd h'.2 (not_le.2 hT2)
  refine ⟨F, F', F'', ⟨hT, fun t ht => ?_, ?_, ?_, fun t ht w => ?_, fun t ht => ?_⟩, ?_, ?_, ?_,
    ?_⟩
  · by_cases hs : t ∈ Icc t₁ t₂
    · rw [(hin' t hs).1.1]
      exact ⟨(hηs.in_shell t hs).1, (hηs.in_shell t hs).2.trans hRR'.le⟩
    · rw [(hout' t fun h' => hs (Ioo_subset_Icc_self h')).1.1]
      exact hγ.in_shell t ht
  · exact hasDerivWithinAt_glue hT1.le h12.le hT2.le hγ.hasDeriv_γ hηs.hasDeriv_γ
      (fun s hs => (hin' s hs).1) (fun s hs => (hout' s hs).1)
  · exact hasDerivWithinAt_glue hT1.le h12.le hT2.le hγ.hasDeriv_γ' hηs.hasDeriv_γ'
      (fun s hs => ⟨(hin' s hs).1.2, (hin' s hs).2⟩)
      (fun s hs => ⟨(hout' s hs).1.2, (hout' s hs).2⟩)
  · by_cases hs : t ∈ Icc t₁ t₂
    · obtain ⟨⟨e, e'⟩, e''⟩ := hin' t hs
      rw [e, e', e'']
      exact hηs.ode t hs w
    · obtain ⟨⟨e, e'⟩, e''⟩ := hout' t fun h' => hs (Ioo_subset_Icc_self h')
      rw [e, e', e'', hodeT _ (hoff t ht hs).le (hγ.in_shell t ht).2]
      exact hγ.ode t ht w
  · by_cases hs : t ∈ Icc t₁ t₂
    · obtain ⟨⟨e, e'⟩, _⟩ := hin' t hs
      rw [e, e']
      exact hηs.unit t hs
    · obtain ⟨⟨e, e'⟩, _⟩ := hout' t fun h' => hs (Ioo_subset_Icc_self h')
      rw [e, e', hg _ (hoff t ht hs).le (hγ.in_shell t ht).2]
      exact hγ.unit t ht
  · exact ((hout' (-T) fun h' => hnT (Ioo_subset_Icc_self h')).1.1).symm
  · exact ((hout' (-T) fun h' => hnT (Ioo_subset_Icc_self h')).1.2).symm
  · exact ((hout' T fun h' => hpT (Ioo_subset_Icc_self h')).1.1).symm
  · exact ((hout' T fun h' => hpT (Ioo_subset_Icc_self h')).1.2).symm

/-- **#1579's layer step for one chord.** Along a chord with lens data the weighted transform of
`P_v ∇f` vanishes, exactly. -/
theorem chordTransform_grad_eq_zero_of_chord {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hf : Differentiable ℝ f) (F : ConformalChordFlow g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    {w : E3 → E3}
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g₁ x (w x) u = fderiv ℝ f x u)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (hlens : ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D (conformalChange f g₁) Dg₂ η η' η'' r₀ R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T) :
    chordTransform g₁ F.DΦ₂ w γ γ' T = 0 := by
  have hT := hγ.hτ
  let Φ₁ : E3 × E3 → ℝ → E3 × E3 := fun _ s => (γ (s - T), γ' (s - T))
  let z : E3 × E3 := (γ (-T), γ' (-T))
  have hacc : ∀ t ∈ Icc (-T) T, γ'' t = F.a₁ (γ t) (γ' t) := fun t ht => by
    rw [← sub_eq_zero]
    refine metric_eq_zero_of_forall hg₁ hc₀ (hγ.in_shell t ht) fun u => ?_
    rw [map_sub, sub_apply, ← sub_eq_zero]
    linear_combination hγ.ode t ht u - F.accel₁ _ (hγ.in_shell t ht) (γ' t)
      (F.speed _ (hγ.in_shell t ht) _ (hγ.unit t ht)) u
  have hd₁ : ∀ s ∈ Icc (0 : ℝ) (2 * T),
      HasDerivWithinAt (Φ₁ z) (geoField F.a₁ (Φ₁ z s)) (Icc 0 (2 * T)) s := by
    intro s hs
    have := (hasDerivWithinAt_shift hγ.hasDeriv_γ s hs).prodMk
      (hasDerivWithinAt_shift hγ.hasDeriv_γ' s hs)
    rw [hacc _ (shift_mapsTo hs)] at this
    exact this
  have hcγ : ContinuousOn (fun s => γ (s - T)) (Icc 0 (2 * T)) := fun s hs =>
    (hasDerivWithinAt_shift hγ.hasDeriv_γ s hs).continuousWithinAt
  have hcγ' : ContinuousOn (fun s => γ' (s - T)) (Icc 0 (2 * T)) := fun s hs =>
    (hasDerivWithinAt_shift hγ.hasDeriv_γ' s hs).continuousWithinAt
  have hcp : ContinuousOn (Φ₁ z) (Icc 0 (2 * T)) := hcγ.prodMk hcγ'
  have hmaps : MapsTo (fun s => (Φ₁ z s, 2 * T - s)) (Icc 0 (2 * T)) (univ ×ˢ Ici 0) :=
    fun s hs => ⟨trivial, show (0 : ℝ) ≤ 2 * T - s by linarith [hs.2]⟩
  have hFc : ContinuousOn (fun s => F.Φ₂ (Φ₁ z s) (2 * T - s)) (Icc 0 (2 * T)) :=
    F.cont_Φ.comp (hcp.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
  have hcont : ContinuousOn (fun s => F.DΦ₂ (Φ₁ z s) (2 * T - s)
      (geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s))) (Icc 0 (2 * T)) := by
    have hD : ContinuousOn (fun s => F.DΦ₂ (Φ₁ z s) (2 * T - s)) (Icc 0 (2 * T)) :=
      F.cont_D.comp (hcp.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
    have hV : ContinuousOn (fun s => geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s))
        (Icc 0 (2 * T)) := by
      have e1 := F.cont_a₁.comp_continuousOn hcp
      have e2 := F.cont_a₂.comp_continuousOn hcp
      exact (hcγ'.prodMk e1).sub (hcγ'.prodMk e2)
    exact hD.clm_apply hV
  have hid := su_identity (by linarith : (0 : ℝ) ≤ 2 * T) (by simp [Φ₁, z]) hd₁
    (fun s hs => F.hasFDeriv _ _ (by linarith [hs.2]))
    (fun s hs => F.transport _ _ (by linarith [hs.2])) (F.init _) hFc hcont
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hlens
  have hend : Φ₁ z (2 * T) - F.Φ₂ z (2 * T) = 0 := by
    have := F.traj η η' η'' T hη (2 * T) ⟨by linarith, le_rfl⟩
    simp only [z, e1, e2] at this ⊢
    rw [this]
    change (γ (2 * T - T), γ' (2 * T - T)) - (η (2 * T - T), η' (2 * T - T)) = 0
    rw [show 2 * T - T = T by ring, e3, e4, sub_self]
  rw [hend] at hid
  have hpt : ∀ s ∈ uIcc (0 : ℝ) (2 * T), F.DΦ₂ (Φ₁ z s) (2 * T - s)
      (geoField F.a₁ (Φ₁ z s) - geoField F.a₂ (Φ₁ z s)) =
      -F.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hx := hγ.in_shell _ (shift_mapsTo hs)
    have hV := F.speed _ hx _ (hγ.unit _ (shift_mapsTo hs))
    have hP := conformal_accel_eq_projP hR hc₀ hg₁ hg₂ hf hx (hw _ hx)
      (F.accel₁ _ hx (γ' (s - T)) hV) (F.accel₂ _ hx (γ' (s - T)) hV)
    rw [← map_neg]
    congr 1
    change (γ' (s - T), F.a₁ (γ (s - T)) (γ' (s - T))) -
      (γ' (s - T), F.a₂ (γ (s - T)) (γ' (s - T))) = _
    rw [Prod.mk_sub_mk, sub_self, ← neg_sub, hP, Prod.neg_mk, neg_zero]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg] at hid
  unfold chordTransform
  exact neg_eq_zero.mp hid.symm

/-- **The transform of `∇f` vanishes on a chord near `B`.** The setting of `V7Statement` (`g₂ =
e^{2f} g₁`, `f = 0` for `‖z‖ ≥ R`, the bounds and the convexity up to `R'`), with the lens data
only on the chords of `S_R` lying in the closed set `B`: the transform vanishes on every chord with
exits on `S_{R'}` whose points with `‖·‖ < R` lie in `B`. -/
theorem chordTransform_grad_eq_zero_local {f : E3 → ℝ} {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' c₀ C M c₀' C' M' : ℝ} {B : Set E3}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M') (hconv : 3 / (2 * c₀) * M * R' < 1)
    (hconf : g₂ = conformalChange f g₁) (hf : ContDiff ℝ 1 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (Fl : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R') (hB : IsClosed B)
    (hlens : LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R B) {w : E3 → E3}
    (hw : ∀ x ∈ outerShell3D r₀ R', ∀ u, g₁ x (w x) u = fderiv ℝ f x u)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R' T)
    (h1 : ‖γ (-T)‖ = R') (h2 : ‖γ T‖ = R') (hγB : ∀ t ∈ Icc (-T) T, ‖γ t‖ < R → γ t ∈ B) :
    chordTransform g₁ Fl.DΦ₂ w γ γ' T = 0 := by
  have hR : 0 < R := hr₀.trans hrR
  have hR' : 0 < R' := hR.trans hRR'
  have hconvR : 3 / (2 * c₀) * M * R < 1 := by
    have h0 : 0 ≤ 3 / (2 * c₀) * M := mul_nonneg (by positivity) hM
    exact (mul_le_mul_of_nonneg_left hRR'.le h0).trans_lt hconv
  have hext := chordLensData_extend_of_convex hRR' (fun x hx _ => by
      rw [hconf]; exact conformalChange_eq_of_vanish hf0 x hx)
    (deriv_eq_of_conformal hR hRR'.le hg₁ hg₂ hconf hf hf0)
    (shellsConvex_of_bounds hc₀ hr₀.le hrR.le hRR'.le hconv hg₁)
    (nondeg_of_bounds hc₀ hrR.le hRR'.le hg₁) hc₀ hC hM hR.le (collarBounds_mono hg₁ hRR'.le)
    hconvR hB hlens hγ h1 h2 hγB
  subst hconf
  exact chordTransform_grad_eq_zero_of_chord hR' hc₀ hg₁ hg₂ (hf.differentiable one_ne_zero) Fl
    hw hγ hext

end MathlibExt.Analysis.Scattering.VecLocalLensData3D
