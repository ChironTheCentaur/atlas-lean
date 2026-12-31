/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

/-!
# Velocity-aware chord transfer (`BR-13c`, piece `V5a`)

The transfer of `ThinCapTransferCover3D.chord_transfer_cases` for integrands that depend on the
time, the position and the velocity, valued in any real normed space `E`, as the vector chord
transform needs.

* `integral_shift_cut`: a time-shift identity for integrands cut off by matching conditions.
* `chord_transfer_vel_cases`: a `g`-chord launched in the cap cone either never meets the cap
  where `|e⁻¹ γ| < r`, or it is a time shift of a `G`-shell chord `ξ` on `[a', b']` with both ends
  on `S_R`, and for every `H a' b' u x v` vanishing past `|x| = r` in the shell, the chart-side
  integral of `H a' b' (t - ts) (e⁻¹ γ t) (De⁻¹ (γ t) (γ' t))` over the cap times equals
  `∫ u in a'..b', H a' b' u (ξ u) (ξ' u)`. `H` may read the chord's own interval `[a', b']`.
* `chord_transfer_vel_exit`: the same, with the global side written in the time left to the exit,
  `τ = b' - u`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

namespace MathlibExt.Analysis.Scattering.VecChordTransfer3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Shift and cut-off.** If the times `t ∈ [a, b]` with `P t` are exactly the shifts `u + ts` of
the times `u ∈ [a', b']` with `Q u` (and these land in `(a, b]`), then the integral over `[a, b]`
of `Φ (t - ts)` cut to `P` is the integral over `[a', b']` of `Φ` cut to `Q`, and of any `Ψ`
equal to it almost everywhere. -/
theorem integral_shift_cut {a b a' b' ts : ℝ} (hab : a ≤ b) (ha'b' : a' ≤ b') {P Q : ℝ → Prop}
    [DecidablePred P] [DecidablePred Q] (Φ Ψ : ℝ → E)
    (hfwd : ∀ t ∈ Icc a b, P t → t - ts ∈ Icc a' b' ∧ Q (t - ts))
    (hbwd : ∀ u ∈ Icc a' b', Q u → u + ts ∈ Ioc a b ∧ P (u + ts))
    (hΨ : ∀ᵐ u, u ∈ Ioc a' b' → Ψ u = if Q u then Φ u else 0) :
    ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ u in a'..b', Ψ u := by
  set Hc : ℝ → E := fun u => if Q u then Φ u else 0 with hHc
  set Kf : ℝ → E := (Icc a' b').indicator Hc with hKf
  have hpt : ∀ t ∈ Icc a b, (if P t then Φ (t - ts) else 0) = Kf (t - ts) := by
    intro t ht
    by_cases hP : P t
    · obtain ⟨hm, hq⟩ := hfwd t ht hP
      simp only [hP, ↓reduceIte, hKf, indicator_of_mem hm, hHc, hq]
    · simp only [hP, ↓reduceIte]
      by_cases hm : t - ts ∈ Icc a' b'
      · rw [hKf, indicator_of_mem hm]
        by_cases hq : Q (t - ts)
        · exfalso
          have := (hbwd _ hm hq).2
          rw [show t - ts + ts = t by ring] at this
          exact hP this
        · simp only [hHc, hq, ↓reduceIte]
      · rw [hKf, indicator_of_notMem hm]
  have step1 : ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ t in a..b, Kf (t - ts) :=
    intervalIntegral.integral_congr fun t ht => hpt t (by rwa [uIcc_of_le hab] at ht)
  rw [step1, intervalIntegral.integral_comp_sub_right (fun u => Kf u) ts,
    intervalIntegral.integral_of_le (by linarith)]
  have hKout : ∀ u ∉ Ioc (a - ts) (b - ts), Kf u = 0 := by
    intro u hu
    by_cases hm : u ∈ Icc a' b'
    · rw [hKf, indicator_of_mem hm]
      by_cases hq : Q u
      · exfalso
        have h1 := (hbwd u hm hq).1
        exact hu ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · simp only [hHc, hq, ↓reduceIte]
    · rw [hKf, indicator_of_notMem hm]
  have hBig1 : ∫ u in Ioc (a - ts) (b - ts), Kf u =
      ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_left fun u hu => hKout u hu.2).symm
  have hBig2 : ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u = ∫ u in Icc a' b', Kf u :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_right fun u hu => by rw [hKf, indicator_of_notMem hu.2]
  have hKH : ∫ u in Icc a' b', Kf u = ∫ u in a'..b', Hc u := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := Hc) fun u hu => by
      rw [hKf, indicator_of_mem hu], integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha'b']
  rw [hBig1, hBig2, hKH]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hΨ] with u hu hmem
  rw [uIoc_of_le ha'b'] at hmem
  exact (hu hmem).symm

open scoped Classical in
/-- **Velocity-aware chord transfer, one chord and one chart.** A `g`-chord `γ` launched in the cap
cone either never meets the cap where `|e⁻¹ γ| < r`, or there is a `G`-chord `ξ` of the shell
`r₀ ≤ |z| ≤ R` on `[a', b']`, with both ends on `S_R`, and a shift `ts`, matching positions and
velocities both ways, such that for EVERY integrand `H a' b' u x v` valued in `E` and vanishing at
shell points `|x| > r`, the chart-side integral over the cap times of
`H a' b' (t - ts) (e⁻¹ (γ t)) (De⁻¹ (γ t) (γ' t))` equals
`∫ u in a'..b', H a' b' u (ξ u) (ξ' u)`. -/
theorem chord_transfer_vel_cases (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    (∀ t ∈ Icc a b, ¬ (γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r)) ∨
    ∃ (ξ ξ' ξ'' : ℝ → E3) (a' b' ts : ℝ), a' < b' ∧
      ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b' ∧ ‖ξ a'‖ = R ∧ ‖ξ b'‖ = R ∧
      (∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
        t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t)) ∧
      (∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧ γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧
        ‖e.symm (γ (u + ts))‖ < r ∧ ξ u = e.symm (γ (u + ts)) ∧
        ξ' u = fderiv ℝ e.symm (γ (u + ts)) (γ' (u + ts))) ∧
      ∀ H : ℝ → ℝ → ℝ → E3 → E3 → E,
        (∀ u x v, x ∈ outerShell3D r₀ R → r < ‖x‖ → H a' b' u x v = 0) →
        ∫ t in a..b, (if γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r then
            H a' b' (t - ts) (e.symm (γ t)) (fderiv ℝ e.symm (γ t) (γ' t)) else 0) =
          ∫ u in a'..b', H a' b' u (ξ u) (ξ' u) := by
  classical
  rcases chord_transfer_cases (E := ℝ) (f := fun _ => (0 : ℝ)) h5g hG hgm hch hr₀ hr₀r hrR hRR'
    hc₀ hC hM hg hconv hK0 hK hc₀' hC' hM' hg' hconv' hK0' hK' hη hcapW (fun _ _ _ => rfl)
    γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    ⟨hno, -⟩ | ⟨ξ, ξ', ξ'', a', b', ts, hab', hξ, hξa, hξb, hmatch, hback, -⟩
  · exact Or.inl hno
  refine Or.inr ⟨ξ, ξ', ξ'', a', b', ts, hab', hξ, hξa, hξb, hmatch, hback, fun H hH0 => ?_⟩
  set P : ℝ → Prop := fun t => γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r with hPdef
  set Φ : ℝ → E := fun u => H a' b' u (ξ u) (ξ' u) with hΦdef
  have hcongr : ∫ t in a..b, (if P t then
        H a' b' (t - ts) (e.symm (γ t)) (fderiv ℝ e.symm (γ t) (γ' t)) else 0) =
      ∫ t in a..b, (if P t then Φ (t - ts) else 0) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    by_cases hP : P t
    · obtain ⟨-, h1, h2⟩ := hmatch t ht hP.1 hP.2
      simp only [hP, ↓reduceIte, hΦdef, h1, h2]
    · simp only [hP, ↓reduceIte]
  rw [hcongr]
  have hR : 0 < R := hr₀.trans_le (hr₀r.le.trans hrR)
  have hκR : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hξc : ContinuousOn ξ (Icc a' b') := fun u hu => (hξ.hasDeriv_γ u hu).continuousWithinAt
  have hnull := volume_level_eq_zero (ψ := fun u => ‖ξ u‖ ^ 2 / 2)
    (ψ' := fun u => inner ℝ (ξ u) (ξ' u)) hκR ((hξc.norm.pow 2).div_const 2)
    (shell_normSq_above hc₀ hC hM hR.le hconv hg hξ) (r ^ 2 / 2)
  refine integral_shift_cut hab.le hab'.le (Q := fun u => ‖ξ u‖ < r) Φ Φ
    (fun t ht hP => ?_) (fun u hu hq => ?_) ?_
  · obtain ⟨h0, h1, -⟩ := hmatch t ht hP.1 hP.2
    exact ⟨h0, by rw [h1]; exact hP.2⟩
  · obtain ⟨h0, h1, h2, -⟩ := hback u hu hq
    exact ⟨h0, h1, h2⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu hmem
    have hmem' : u ∈ Icc a' b' := Ioc_subset_Icc_self hmem
    split_ifs with hξr
    · rfl
    · have hne : ‖ξ u‖ ≠ r := fun h => hu ⟨hmem', by simp only [h]⟩
      exact hH0 u _ _ (hξ.in_shell u hmem') (lt_of_le_of_ne (not_lt.1 hξr) hne.symm)

/-- **Exit-time form.** An integral over `[a', b']` in the time left to the exit `τ = b' - u`. -/
theorem integral_exit_time (a' b' : ℝ) (Ψ : ℝ → E) :
    ∫ u in a'..b', Ψ u = ∫ τ in (0 : ℝ)..(b' - a'), Ψ (b' - τ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => Ψ u) b', sub_zero, sub_sub_cancel]

open scoped Classical in
/-- **`chord_transfer_vel_cases` in exit time.** The same transfer, with the global side written in
the time `τ = b' - u` left until the chord `ξ` exits through `S_R` at `b'`. -/
theorem chord_transfer_vel_exit (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    (∀ t ∈ Icc a b, ¬ (γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r)) ∨
    ∃ (ξ ξ' ξ'' : ℝ → E3) (a' b' ts : ℝ), a' < b' ∧
      ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b' ∧ ‖ξ a'‖ = R ∧ ‖ξ b'‖ = R ∧
      (∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
        t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t)) ∧
      (∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧ γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧
        ‖e.symm (γ (u + ts))‖ < r ∧ ξ u = e.symm (γ (u + ts)) ∧
        ξ' u = fderiv ℝ e.symm (γ (u + ts)) (γ' (u + ts))) ∧
      ∀ H : ℝ → ℝ → ℝ → E3 → E3 → E,
        (∀ u x v, x ∈ outerShell3D r₀ R → r < ‖x‖ → H a' b' u x v = 0) →
        ∫ t in a..b, (if γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r then
            H a' b' (t - ts) (e.symm (γ t)) (fderiv ℝ e.symm (γ t) (γ' t)) else 0) =
          ∫ τ in (0 : ℝ)..(b' - a'), H a' b' (b' - τ) (ξ (b' - τ)) (ξ' (b' - τ)) := by
  rcases chord_transfer_vel_cases (E := E) h5g hG hgm hch hr₀ hr₀r hrR hRR' hc₀ hC hM hg hconv
    hK0 hK hc₀' hC' hM' hg' hconv' hK0' hK' hη hcapW γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h | ⟨ξ, ξ', ξ'', a', b', ts, h1, h2, h3, h4, h5, h6, hH⟩
  · exact Or.inl h
  · refine Or.inr ⟨ξ, ξ', ξ'', a', b', ts, h1, h2, h3, h4, h5, h6, fun H hH0 => ?_⟩
    rw [hH H hH0, integral_exit_time a' b' fun u => H a' b' u (ξ u) (ξ' u)]

end MathlibExt.Analysis.Scattering.VecChordTransfer3D
