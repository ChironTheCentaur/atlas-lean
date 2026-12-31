/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
public import MathlibExt.Analysis.ODE.SmoothDependence
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The limit level map is smooth across the inner sphere (`BR-NL`, rung `L-B3c`)


## Route (planner RULING 27)

The `1`-jet `(Ψ, DΨ)` of an isometry solves the jet equation
`D²Ψ (u, w) = Γ₂ (Ψ) (DΨ u, DΨ w) - DΨ (Γ₁ (u, w))` (`L-B1`). Along the radial ray `t ↦ eᵗ p` the
state `(eᵗ p, Ψ (eᵗ p), DΨ (eᵗ p))` is an integral curve of the AUTONOMOUS field
`V (p, y, L) = (p, L p, Γ₂ (y) (L p) ∘ L - L ∘ Γ₁ (p) (p))` (`jetField`). Cut `V` off by a smooth
`χ` equal to `1` near the compact set of true jets over a thin closed band: the cut-off field is
smooth with compact support, so it has a global flow `θ`, smooth in the initial point by
`ODE.contDiffOn_solutions`. The map `x ↦ θ (log (‖x‖ / r₁), jets of Ψ at r₁ x / ‖x‖)`, defined for
all `x ≠ 0`, is smooth and agrees with `Ψ̄` on the band by ODE uniqueness. No exponential charts and
no patching: one formula.

## General part

* `exists_cutoff`: a smooth compactly supported `χ` equal to `1` near a compact `K`, supported
  in an open `U ⊇ K` (finite-dimensional normed spaces, through Mathlib's smooth Urysohn lemma).
* `exists_global_flow`: a `C¹` compactly supported autonomous field has, for every `T > 0`, a family
  of integral curves on `(-T, T)` through every point, smooth jointly in time and initial point.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff NNReal Manifold

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitLevelSmooth3D

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth cut-off** equal to `1` on a neighbourhood of a compact set `K` and with compact
topological support inside an open `U ⊇ K`. -/
theorem exists_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ EqOn χ 1 W := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hδ2 : 0 < δ / 2 := by positivity
  have hs : IsClosed (thickening δ K)ᶜ := isOpen_thickening.isClosed_compl
  have ht : IsClosed (cthickening (δ / 2) K) := isClosed_cthickening
  have hd : Disjoint (thickening δ K)ᶜ (cthickening (δ / 2) K) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ (by linarith) K)
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := ⊤) hs ht hd
  have hfc : ContDiff ℝ ∞ (f : E → ℝ) := by
    have := f.contMDiff
    rw [contMDiff_iff_contDiff] at this
    exact this
  have hsupp : tsupport (f : E → ℝ) ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra hx'
    exact hx (hf0 (fun hxt => hx' (thickening_subset_cthickening δ K hxt)))
  refine ⟨f, hfc, ?_, hsupp.trans hδU, thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening hδ2 K, fun x hx => hf1 (thickening_subset_cthickening _ _ hx)⟩
  exact hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp

/-- **Global flow of a compactly supported field.** A `C^∞` field with compact support has, for
every `T > 0`, integral curves on `(-T, T)` through every initial point, smooth jointly in time and
initial point. -/
theorem exists_global_flow {V : E → E} (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V)
    {T : ℝ} (hT : 0 < T) :
    ∃ θ : ℝ × E → E, (∀ x, θ (0, x) = x) ∧
      (∀ x, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t) ∧
      ContDiffOn ℝ ∞ θ (Ioo (-T) T ×ˢ univ) := by
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuous hV.continuous
  set L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  set Tn : ℝ≥0 := ⟨T, hT.le⟩
  set a : ℝ≥0 := L * Tn
  have hT0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hPL : ∀ x : E, IsPicardLindelof (fun _ => V) (tmin := -T) (tmax := T) ⟨0, hT0⟩ x a 0 L K :=
    fun x => IsPicardLindelof.of_time_independent
      (fun y _ => (hC y).trans (le_max_left _ _)) (hK.lipschitzOnWith)
      (le_of_eq (by simp only [a, Tn, sub_zero, sub_neg_eq_add, zero_add, max_self,
        NNReal.coe_zero]; rfl))
  have hex := fun x => (hPL x).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hex
  set θ : ℝ × E → E := fun p => α p.2 p.1
  have hθd : ∀ x, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => θ (s, x)) (V (θ (t, x))) t :=
    fun x t ht => (hα x t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨θ, fun x => hα0 x, hθd, ?_⟩
  refine ODE.contDiffOn_solutions (U := univ) (t₀ := 0) (V := V) le_top isOpen_univ isOpen_univ
    isOpen_Ioo ordConnected_Ioo hV.contDiffOn (mapsTo_univ _ _) (fun x _ => hα0 x)
    (fun x _ t ht => (hθd x t ht).hasDerivWithinAt) ⟨by linarith, hT⟩

/-- An injective endomorphism of a finite-dimensional space is bounded below. -/
theorem exists_lower_bound_of_injective {L : E →L[ℝ] E} (hL : Function.Injective L) :
    ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
  set e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have he : ∀ v, e v = L v := fun v => rfl
  refine ⟨(‖(e.symm : E →L[ℝ] E)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
  have h1 : ‖v‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖L v‖ := by
    calc ‖v‖ = ‖(e.symm : E →L[ℝ] E) (e v)‖ := by simp
      _ ≤ _ := by rw [he]; exact ContinuousLinearMap.le_opNorm _ _
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (L v)]

/-- **Injective derivatives form an open set.** -/
theorem eventually_injective_fderiv {F : E → E} {z : E} (hF : ContDiffAt ℝ 1 F z)
    (hz : Function.Injective (fderiv ℝ F z)) :
    ∀ᶠ y in 𝓝 z, Function.Injective (fderiv ℝ F y) := by
  obtain ⟨c, hc, hcv⟩ := exists_lower_bound_of_injective hz
  have hcont : ContinuousAt (fderiv ℝ F) z := (hF.fderiv_right (m := 0) (by norm_num)).continuousAt
  filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ (half_pos hc))] with y hy
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [dist_eq_norm] at hy
  have h1 := hcv v
  have h2 : ‖(fderiv ℝ F z) v‖ ≤ c / 2 * ‖v‖ := by
    have : (fderiv ℝ F z) v = -((fderiv ℝ F y - fderiv ℝ F z) v) := by
      simp [hv]
    rw [this, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.1 this

/-- **Local injectivity** at a point with injective derivative (inverse function theorem). -/
theorem eventually_injOn {F : E → E} {z : E} (hF : ContDiffAt ℝ 1 F z)
    (hz : Function.Injective (fderiv ℝ F z)) :
    ∃ N ∈ 𝓝 z, InjOn F N := by
  set e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F z).toLinearMap hz).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt F (e : E →L[ℝ] E) z := by
    have : (e : E →L[ℝ] E) = fderiv ℝ F z := by ext v; rfl
    rw [this]
    exact hF.hasStrictFDerivAt (hF.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph F).source,
    (hs.toOpenPartialHomeomorph F).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  have := (hs.toOpenPartialHomeomorph F).injOn
  simpa using this

/-- **Injective near a compact set.** A `C¹` map on an open `O` that is injective on a compact
`C ⊆ O`, with injective derivative at every point of `C`, is injective with injective derivative on
an open neighbourhood of `C`. -/
theorem exists_open_injOn {F : E → E} {O C : Set E} (hO : IsOpen O) (hC : IsCompact C)
    (hCO : C ⊆ O) (hF : ContDiffOn ℝ 1 F O) (hinj : InjOn F C)
    (hD : ∀ z ∈ C, Function.Injective (fderiv ℝ F z)) :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ W ⊆ O ∧ InjOn F W ∧
      ∀ z ∈ W, Function.Injective (fderiv ℝ F z) := by
  -- the open set of injective derivatives
  set D : Set E := {z | z ∈ O ∧ ∀ᶠ y in 𝓝 z, y ∈ O ∧ Function.Injective (fderiv ℝ F y)}
  have hDo : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [hz.2.eventually_nhds] with y hy using ⟨hy.self_of_nhds.1, hy⟩
  have hCD : C ⊆ D := fun z hz => ⟨hCO hz, (hO.eventually_mem (hCO hz)).and
    (eventually_injective_fderiv (hF.contDiffAt (hO.mem_nhds (hCO hz))) (hD z hz))⟩
  obtain ⟨δ₀, hδ₀, hδ₀D⟩ := hC.exists_cthickening_subset_open hDo hCD
  -- injective on some thickening, by compactness
  have key : ∃ δ > 0, δ ≤ δ₀ ∧ InjOn F (thickening δ C) := by
    by_contra hcon
    push Not at hcon
    have hn : ∀ n : ℕ, ∃ x y, x ∈ thickening (δ₀ / (n + 1)) C ∧ y ∈ thickening (δ₀ / (n + 1)) C ∧
        F x = F y ∧ x ≠ y := by
      intro n
      have h := hcon (δ₀ / (n + 1)) (by positivity)
        (div_le_self hδ₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      simp only [InjOn, not_forall] at h
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
      exact ⟨x, y, hx, hy, hxy, hne⟩
    choose x y hx hy hxy hne using hn
    have hKc : IsCompact (cthickening δ₀ C) := hC.cthickening
    have hsub : ∀ n : ℕ, thickening (δ₀ / (n + 1)) C ⊆ cthickening δ₀ C := fun n =>
      (thickening_subset_cthickening _ _).trans (cthickening_mono
        (div_le_self hδ₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) _)
    obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ := (hKc.prod hKc).tendsto_subseq
      (x := fun n => (x n, y n)) fun n => ⟨hsub n (hx n), hsub n (hy n)⟩
    have hlx : Tendsto (x ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have hly : Tendsto (y ∘ φ) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    -- the limits lie in `C`
    have hdist : ∀ {w : ℕ → E} {c : E}, (∀ n : ℕ, w n ∈ thickening (δ₀ / (n + 1)) C) →
        Tendsto (w ∘ φ) atTop (𝓝 c) → c ∈ C := by
      intro w c hw hwc
      have hne : C.Nonempty := by
        obtain ⟨z, hz, -⟩ := mem_thickening_iff.1 (hw 0)
        exact ⟨z, hz⟩
      rw [← hC.isClosed.closure_eq, mem_closure_iff_infDist_zero hne]
      have h1 : Tendsto (fun n => infDist ((w ∘ φ) n) C) atTop (𝓝 (infDist c C)) :=
        ((continuous_infDist_pt C).tendsto c).comp hwc
      have h2 : Tendsto (fun n : ℕ => δ₀ / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
        simpa [div_eq_mul_inv] using this.inv_tendsto_atTop.const_mul δ₀
      refine le_antisymm (le_of_tendsto_of_tendsto' h1 h2 fun n => ?_) infDist_nonneg
      exact ((mem_thickening_iff_infDist_lt hne).1 (hw (φ n))).le
    have ha := hdist hx hlx
    have hb := hdist hy hly
    -- `F a = F b`, so `a = b`
    have hFa : Tendsto (F ∘ x ∘ φ) atTop (𝓝 (F a)) :=
      ((hF.continuousOn.continuousAt (hO.mem_nhds (hCO ha))).tendsto).comp hlx
    have hFb : Tendsto (F ∘ y ∘ φ) atTop (𝓝 (F b)) :=
      ((hF.continuousOn.continuousAt (hO.mem_nhds (hCO hb))).tendsto).comp hly
    have hFab : F a = F b := tendsto_nhds_unique hFa (by
      refine hFb.congr fun n => ?_
      simp [hxy])
    have hab' : a = b := hinj ha hb hFab
    subst hab'
    obtain ⟨N, hN, hNinj⟩ := eventually_injOn (hF.contDiffAt (hO.mem_nhds (hCO ha))) (hD a ha)
    obtain ⟨n, hn1, hn2⟩ := ((hlx.eventually hN).and (hly.eventually hN)).exists
    exact hne (φ n) (hNinj hn1 hn2 (hxy (φ n)))
  obtain ⟨δ, hδ, hδδ₀, hδinj⟩ := key
  have hthD : thickening δ C ⊆ D :=
    (thickening_subset_cthickening _ _).trans ((cthickening_mono hδδ₀ _).trans hδ₀D)
  refine ⟨thickening δ C, isOpen_thickening, self_subset_thickening hδ C,
    fun z hz => (hthD hz).1, hδinj, fun z hz => (hthD hz).2.self_of_nhds.2⟩

end General

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial `1`-jet field on states `(p, y, L)`: `p' = p`, `y' = L p`,
`L' = Γ₂ (y) (L p) ∘ L - L ∘ Γ₁ (p) (p)` (the jet equation along the direction `p`). -/
def jetField (Γ₁ Γ₂ : E → E →L[ℝ] E →L[ℝ] E) (X : E × (E × (E →L[ℝ] E))) :
    E × (E × (E →L[ℝ] E)) :=
  (X.1, (X.2.2 X.1, (Γ₂ X.2.1 (X.2.2 X.1)).comp X.2.2 - X.2.2.comp (Γ₁ X.1 X.1)))

theorem contDiffOn_jetField {Γ₁ Γ₂ : E → E →L[ℝ] E →L[ℝ] E} {U₁ U₂ : Set E}
    (hΓ₁ : ContDiffOn ℝ ∞ Γ₁ U₁) (hΓ₂ : ContDiffOn ℝ ∞ Γ₂ U₂) :
    ContDiffOn ℝ ∞ (jetField Γ₁ Γ₂) (U₁ ×ˢ (U₂ ×ˢ univ)) := by
  set S := U₁ ×ˢ (U₂ ×ˢ (univ : Set (E →L[ℝ] E)))
  have h1 : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => X.1) S := contDiffOn_fst
  have hy : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => X.2.1) S :=
    contDiff_fst.comp_contDiffOn contDiffOn_snd
  have hL : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => X.2.2) S :=
    contDiff_snd.comp_contDiffOn contDiffOn_snd
  have hLp : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => X.2.2 X.1) S := hL.clm_apply h1
  have hG₂ : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => Γ₂ X.2.1) S :=
    hΓ₂.comp hy fun X hX => hX.2.1
  have hG₁ : ContDiffOn ℝ ∞ (fun X : E × (E × (E →L[ℝ] E)) => Γ₁ X.1) S :=
    hΓ₁.comp h1 fun X hX => hX.1
  exact h1.prodMk (hLp.prodMk (((hG₂.clm_apply hLp).clm_comp hL).sub
    (hL.clm_comp (hG₁.clm_apply h1))))

end Jet

open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

section Extension

variable {Ψ : 𝔼 → 𝔼} {Γ₁ Γ₂ : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼} {τ ρ A B : ℝ}

/-- Along the ray `t ↦ eᵗ p` inside the open shell, the `1`-jet of a solution of the jet equation is
an integral curve of `jetField`. -/
theorem hasDerivAt_jet_ray (hΨ : ContDiffOn ℝ ∞ Ψ (openShell τ ρ))
    (hjet : ∀ z ∈ openShell τ ρ, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w))
    {p : 𝔼} {t : ℝ} (ht : Real.exp t • p ∈ openShell τ ρ) :
    HasDerivAt (fun s => (Real.exp s • p, (Ψ (Real.exp s • p), fderiv ℝ Ψ (Real.exp s • p))))
      (jetField Γ₁ Γ₂ (Real.exp t • p, (Ψ (Real.exp t • p), fderiv ℝ Ψ (Real.exp t • p)))) t := by
  set z := Real.exp t • p
  have hc : HasDerivAt (fun s => Real.exp s • p) z t := (Real.hasDerivAt_exp t).smul_const p
  have hd := hΨ.contDiffAt (isOpen_openShell τ ρ |>.mem_nhds ht)
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ z) z := (hd.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) z) z :=
    ((hd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  refine (hc.prodMk ((h1.comp_hasDerivAt t hc).prodMk (h2.comp_hasDerivAt t hc))).congr_deriv ?_
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext w
  simp [jetField, hjet z ht]

/-- **`L-B3c`, smoothness across the inner sphere.** A `C^∞` solution `Ψ` of the jet equation on the
open shell `τ < ‖z‖ < ρ` with bounded first and second derivatives (`ShellJets`, `L-B1`), whose
Christoffel fields `Γ₁`, `Γ₂` are smooth on open sets containing the thin closed band
`τ ≤ ‖z‖ ≤ τ + s₀` and its image under `Ψ̄`, has a `C^∞` extension `F` to `τ / 2 < ‖z‖ < ρ` equal to
`Ψ̄ = shellExt τ ρ Ψ` on the band `τ ≤ ‖z‖ < ρ`. (`F` is not claimed to be an isometry inside
`S_τ`.) -/
theorem exists_contDiffOn_extension
    (J : ShellJets Ψ (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ)) τ ρ A B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (openShell τ ρ))
    (hjet : ∀ z ∈ openShell τ ρ, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w))
    {U₁ U₂ : Set 𝔼} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΓ₁ : ContDiffOn ℝ ∞ Γ₁ U₁) (hΓ₂ : ContDiffOn ℝ ∞ Γ₂ U₂)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀ρ : τ + s₀ < ρ)
    (h₁ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → z ∈ U₁)
    (h₂ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → shellExt τ ρ Ψ z ∈ U₂) :
    ∃ F : 𝔼 → 𝔼, ContDiffOn ℝ ∞ F (openShell (τ / 2) ρ) ∧
      ∀ z ∈ band τ ρ, F z = shellExt τ ρ Ψ z := by
  have hτ := J.hτ
  set r₁ := τ + s₀ with hr₁
  have hr₁pos : 0 < r₁ := by linarith
  -- the true jets over the closed band `C`
  set C : Set 𝔼 := {z | τ ≤ ‖z‖ ∧ ‖z‖ ≤ r₁}
  have hCb : C ⊆ band τ ρ := fun z hz => ⟨hz.1, hz.2.trans_lt hs₀ρ⟩
  have hCc : IsCompact C := (isCompact_closedBall (0 : 𝔼) r₁).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun z hz => by simpa using hz.2)
  set j : 𝔼 → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) :=
    fun z => (z, (shellExt τ ρ Ψ z, shellExt τ ρ (fderiv ℝ Ψ) z))
  have hjc : ContinuousOn j (band τ ρ) :=
    continuousOn_id.prodMk ((continuousOn_shellExt J.hτ J.hτρ J.d1 J.b1).prodMk
      (continuousOn_shellExt J.hτ J.hτρ J.d2 J.b2))
  set K := j '' C
  have hKc : IsCompact K := hCc.image_of_continuousOn (hjc.mono hCb)
  set U : Set (𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼))) := U₁ ×ˢ (U₂ ×ˢ univ)
  have hUo : IsOpen U := hU₁.prod (hU₂.prod isOpen_univ)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨h₁ z hz.1 hz.2, h₂ z hz.1 hz.2, trivial⟩
  obtain ⟨χ, hχ, hχc, hχU, W, -, hKW, hχW⟩ := exists_cutoff hKc hUo hKU
  -- the cut-off field
  set V : 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) := fun X => χ X • jetField Γ₁ Γ₂ X
  have hjf := contDiffOn_jetField hΓ₁ hΓ₂ (U₁ := U₁) (U₂ := U₂)
  have hV : ContDiff ℝ ∞ V := by
    refine contDiff_iff_contDiffAt.2 fun X => ?_
    by_cases hX : X ∈ U
    · exact hχ.contDiffAt.smul (hjf.contDiffAt (hUo.mem_nhds hX))
    · have h0 : χ =ᶠ[𝓝 X] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hX (hχU h))
      refine contDiffAt_const (c := (0 : 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with Y hY
      change χ Y • jetField Γ₁ Γ₂ Y = 0
      rw [hY, Pi.zero_apply, zero_smul]
  have hVc : HasCompactSupport V := by
    refine hχc.mono' fun X hX => subset_tsupport _ fun h0 => hX ?_
    change χ X • jetField Γ₁ Γ₂ X = 0
    rw [h0, zero_smul]
  have hVK : ∀ X ∈ K, V X = jetField Γ₁ Γ₂ X := fun X hX => by
    change χ X • jetField Γ₁ Γ₂ X = _
    rw [hχW (hKW hX), Pi.one_apply, one_smul]
  obtain ⟨LV, hLV⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  -- the flow
  set T := Real.log (2 * r₁ / τ) + 1
  have hlog : 0 < Real.log (2 * r₁ / τ) :=
    Real.log_pos (by rw [lt_div_iff₀ hτ]; linarith)
  have hT : 0 < T := by positivity
  obtain ⟨θ, hθ0, hθd, hθc⟩ := exists_global_flow hV hVc hT
  -- initial data on the sphere `‖q‖ = r₁`
  set q : 𝔼 → 𝔼 := fun x => (r₁ / ‖x‖) • x
  have hq : ∀ x : 𝔼, x ≠ 0 → ‖q x‖ = r₁ := fun x hx => by
    simp only [q, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hr₁pos]
    field_simp
  have hqS : ∀ x : 𝔼, x ≠ 0 → q x ∈ openShell τ ρ := fun x hx => by
    rw [openShell, mem_ofPred_eq, hq x hx]; constructor <;> linarith
  set X₀ : 𝔼 → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) := fun x => (q x, (Ψ (q x), fderiv ℝ Ψ (q x)))
  set Φf : 𝔼 → 𝔼 := fun x => (θ (Real.log (‖x‖ / r₁), X₀ x)).2.1
  -- agreement with the jets on the band, by ODE uniqueness along the ray
  have hagree : ∀ x ∈ band τ ρ, ‖x‖ ≤ r₁ → θ (Real.log (‖x‖ / r₁), X₀ x) = j x := by
    intro x hx hxr
    have hx0 : x ≠ 0 := by
      rintro rfl; have h := hx.1; rw [norm_zero] at h; linarith
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set p := q x
    set a := Real.log (‖x‖ / r₁)
    have ha0 : a ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hr₁pos]; exact hxr)
    have hea : Real.exp a = ‖x‖ / r₁ := Real.exp_log (by positivity)
    have hnorm : ∀ t, ‖Real.exp t • p‖ = Real.exp t * r₁ := fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), hq x hx0]
    have hpa : Real.exp a • p = x := by
      simp only [p, q, hea, smul_smul]
      rw [div_mul_div_comm, mul_comm r₁, div_self (by positivity), one_smul]
    have hmemC : ∀ t ∈ Icc a 0, Real.exp t • p ∈ C := by
      intro t ht
      have h1 : Real.exp a ≤ Real.exp t := Real.exp_le_exp.2 ht.1
      have h2 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht.2
      rw [hea] at h1
      refine ⟨?_, ?_⟩ <;> rw [hnorm]
      · calc τ ≤ ‖x‖ := hx.1
          _ = ‖x‖ / r₁ * r₁ := by field_simp
          _ ≤ Real.exp t * r₁ := by gcongr
      · calc Real.exp t * r₁ ≤ 1 * r₁ := by gcongr
          _ = r₁ := one_mul _
    have hmemS : ∀ t, a < t → t < Real.log (ρ / r₁) → Real.exp t • p ∈ openShell τ ρ := by
      intro t h1 h2
      have e1 : Real.exp a < Real.exp t := Real.exp_lt_exp.2 h1
      have e2 : Real.exp t < ρ / r₁ := by
        rw [← Real.exp_log (div_pos (by linarith) hr₁pos : (0 : ℝ) < ρ / r₁)]
        exact Real.exp_lt_exp.2 h2
      rw [hea] at e1
      refine ⟨?_, ?_⟩ <;> rw [hnorm]
      · calc τ ≤ ‖x‖ := hx.1
          _ = ‖x‖ / r₁ * r₁ := by field_simp
          _ < Real.exp t * r₁ := by gcongr
      · calc Real.exp t * r₁ < ρ / r₁ * r₁ := by gcongr
          _ = ρ := by field_simp
    have hlogρ : 0 < Real.log (ρ / r₁) := Real.log_pos (by rw [lt_div_iff₀ hr₁pos]; linarith)
    set c : ℝ → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) := fun t => j (Real.exp t • p)
    set c' : ℝ → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) :=
      fun t => (Real.exp t • p, (Ψ (Real.exp t • p), fderiv ℝ Ψ (Real.exp t • p)))
    have hcc' : ∀ t, a < t → t < Real.log (ρ / r₁) → c t = c' t := fun t h1 h2 => by
      have hm := hmemS t h1 h2
      simp only [c, c', j, shellExt_eq J.d1 hm, shellExt_eq J.d2 hm]
    have hcd : ∀ t ∈ Ioc a 0, HasDerivAt c (V (c t)) t := by
      intro t ht
      have hev : c =ᶠ[𝓝 t] c' := by
        filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans_lt hlogρ)] with s hs
        exact hcc' s hs.1 hs.2
      rw [hVK _ ⟨_, hmemC t (Ioc_subset_Icc_self ht), rfl⟩,
        show j (Real.exp t • p) = c' t from hcc' t ht.1 (ht.2.trans_lt hlogρ)]
      exact (hasDerivAt_jet_ray hΨ hjet (hmemS t ht.1 (ht.2.trans_lt hlogρ))).congr_of_eventuallyEq
        hev
    have hcont : ContinuousOn c (Icc a 0) :=
      hjc.comp ((Real.continuous_exp.smul continuous_const).continuousOn)
        (fun t ht => hCb (hmemC t ht))
    have haT : -T < a := by
      have : Real.log (τ / (2 * r₁)) ≤ a := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ (by positivity) hr₁pos]
        nlinarith [hx.1]
      have e : Real.log (τ / (2 * r₁)) = - Real.log (2 * r₁ / τ) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hIT : Icc a 0 ⊆ Ioo (-T) T := fun t ht => ⟨haT.trans_le ht.1, ht.2.trans_lt hT⟩
    set g : ℝ → 𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)) := fun t => θ (t, X₀ x)
    have hgd : ∀ t ∈ Icc a 0, HasDerivAt g (V (g t)) t := fun t ht => hθd _ t (hIT ht)
    have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => univ)
      (K := LV) (fun _ _ => hLV.lipschitzOnWith) hcont
      (fun t ht => (hcd t ht).hasDerivWithinAt) (fun _ _ => trivial)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
      (by
        have hpS : p ∈ openShell τ ρ := hqS x hx0
        simp only [c, g, Real.exp_zero, one_smul, hθ0, j, X₀]
        rw [shellExt_eq J.d1 hpS, shellExt_eq J.d2 hpS])
    have h := heq ⟨le_rfl, ha0⟩
    simp only [c, g, hpa] at h
    exact h.symm
  -- smoothness of the flow formula on `τ / 2 < ‖x‖ < r₁`
  have hΦf : ∀ x : 𝔼, τ / 2 < ‖x‖ → ‖x‖ < r₁ → ContDiffAt ℝ ∞ Φf x := by
    intro x hx1 hx2
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [norm_zero] at hx1; linarith
    have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 => ‖y‖) x := contDiffAt_norm ℝ hx0
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hlogd : ContDiffAt ℝ ∞ (fun y : 𝔼 => Real.log (‖y‖ / r₁)) x :=
      (hn.div_const r₁).log (div_ne_zero hxn hr₁pos.ne')
    have hqd : ContDiffAt ℝ ∞ q x := (contDiffAt_const.div hn hxn).smul contDiffAt_id
    have hΨd : ContDiffAt ℝ ∞ Ψ (q x) :=
      hΨ.contDiffAt (isOpen_openShell τ ρ |>.mem_nhds (hqS x hx0))
    have hDΨd : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) (q x) :=
      (hΨ.fderiv_of_isOpen (isOpen_openShell τ ρ) (m := ∞) le_rfl).contDiffAt
        (isOpen_openShell τ ρ |>.mem_nhds (hqS x hx0))
    have hX₀ : ContDiffAt ℝ ∞ X₀ x :=
      hqd.prodMk ((hΨd.comp x hqd).prodMk (hDΨd.comp x hqd))
    have hin : (Real.log (‖x‖ / r₁), X₀ x) ∈
        Ioo (-T) T ×ˢ (univ : Set (𝔼 × (𝔼 × (𝔼 →L[ℝ] 𝔼)))) := by
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · have : Real.log (τ / (2 * r₁)) < Real.log (‖x‖ / r₁) := by
          refine Real.log_lt_log (by positivity) ?_
          rw [div_lt_div_iff₀ (by positivity) hr₁pos]
          nlinarith
        have e : Real.log (τ / (2 * r₁)) = - Real.log (2 * r₁ / τ) := by
          rw [← Real.log_inv, inv_div]
        linarith
      · have : Real.log (‖x‖ / r₁) < 0 :=
          Real.log_neg (by positivity) (by rw [div_lt_one hr₁pos]; exact hx2)
        linarith
    have hθx : ContDiffAt ℝ ∞ θ (Real.log (‖x‖ / r₁), X₀ x) :=
      hθc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hin)
    exact (contDiff_fst.comp contDiff_snd).contDiffAt.comp x (hθx.comp x (hlogd.prodMk hX₀))
  -- the extension
  classical
  set F : 𝔼 → 𝔼 := fun x => if ‖x‖ < r₁ then Φf x else Ψ x
  have hFb : ∀ z ∈ band τ ρ, F z = shellExt τ ρ Ψ z := by
    intro z hz
    by_cases h : ‖z‖ < r₁
    · simp only [F, h, ite_true, Φf, hagree z hz h.le, j]
    · have hzS : z ∈ openShell τ ρ := ⟨by linarith, hz.2⟩
      simp only [F, h, ite_false, shellExt_eq J.d1 hzS]
  refine ⟨F, fun x hx => ?_, hFb⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : ‖x‖ < r₁
  · refine (hΦf x hx.1 h).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    simp [F, hy]
  · have hxS : x ∈ openShell τ ρ := ⟨by linarith, hx.2⟩
    refine (hΨ.contDiffAt ((isOpen_openShell τ ρ).mem_nhds hxS)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_openShell τ ρ).mem_nhds hxS] with y hy
    rw [hFb y (openShell_subset_band τ ρ hy), shellExt_eq J.d1 hy]

/-- The derivative of a smooth extension of `Ψ̄` is `D̄ = shellExt DΨ` on the band (inner sphere
included, by continuity). -/
theorem fderiv_eq_of_extension (J : ShellJets Ψ (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ)) τ ρ A B)
    {F : 𝔼 → 𝔼} (hF : ContDiffOn ℝ ∞ F (openShell (τ / 2) ρ))
    (hFb : ∀ z ∈ band τ ρ, F z = shellExt τ ρ Ψ z) {z : 𝔼} (hz : z ∈ band τ ρ) :
    fderiv ℝ F z = shellExt τ ρ (fderiv ℝ Ψ) z := by
  have hτ := J.hτ
  have hO : ∀ y ∈ openShell τ ρ, fderiv ℝ F y = fderiv ℝ Ψ y := fun y hy => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_openShell τ ρ).mem_nhds hy] with w hw
    rw [hFb w (openShell_subset_band τ ρ hw), shellExt_eq J.d1 hw]
  have hzO : z ∈ openShell (τ / 2) ρ := ⟨by linarith [hz.1], hz.2⟩
  have hc : ContinuousAt (fderiv ℝ F) z :=
    ((hF.contDiffAt ((isOpen_openShell _ ρ).mem_nhds hzO)).fderiv_right
      (m := 0) (by simp)).continuousAt
  have hnb : (𝓝[openShell τ ρ] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure J.hτ J.hτρ hz)
  have h1 : Tendsto (fderiv ℝ F) (𝓝[openShell τ ρ] z) (𝓝 (fderiv ℝ F z)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fderiv ℝ F) (𝓝[openShell τ ρ] z) (𝓝 (shellExt τ ρ (fderiv ℝ Ψ) z)) := by
    refine (tendsto_ext_d2 J hz).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hO y hy).symm
  exact tendsto_nhds_unique h1 h2

/-- **`L-B3c`, embedding form.** If moreover `Ψ̄` is injective on the band with injective
derivative there (`L-B3b`, `injective_shellExt`), then for every `ρ' < ρ` the smooth extension is
an embedding (injective, injective derivative) on an open neighbourhood `W` of the closed band
`τ ≤ ‖z‖ ≤ ρ'`, and equals `Ψ̄` with derivative `D̄` on the band. -/
theorem exists_embedding_extension
    (J : ShellJets Ψ (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ)) τ ρ A B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (openShell τ ρ))
    (hjet : ∀ z ∈ openShell τ ρ, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w))
    {U₁ U₂ : Set 𝔼} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΓ₁ : ContDiffOn ℝ ∞ Γ₁ U₁) (hΓ₂ : ContDiffOn ℝ ∞ Γ₂ U₂)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀ρ : τ + s₀ < ρ)
    (h₁ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → z ∈ U₁)
    (h₂ : ∀ z : 𝔼, τ ≤ ‖z‖ → ‖z‖ ≤ τ + s₀ → shellExt τ ρ Ψ z ∈ U₂)
    (hinj : InjOn (shellExt τ ρ Ψ) (band τ ρ))
    (hD : ∀ z ∈ band τ ρ, Function.Injective ⇑(shellExt τ ρ (fderiv ℝ Ψ) z : 𝔼 →L[ℝ] 𝔼))
    {ρ' : ℝ} (hρ' : ρ' < ρ) :
    ∃ F : 𝔼 → 𝔼, ∃ W : Set 𝔼, IsOpen W ∧ {z : 𝔼 | τ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ'} ⊆ W ∧
      W ⊆ openShell (τ / 2) ρ ∧ ContDiffOn ℝ ∞ F W ∧ InjOn F W ∧
      (∀ z ∈ W, Function.Injective (fderiv ℝ F z)) ∧
      ∀ z ∈ band τ ρ, F z = shellExt τ ρ Ψ z ∧ fderiv ℝ F z = shellExt τ ρ (fderiv ℝ Ψ) z := by
  have hτ := J.hτ
  obtain ⟨F, hF, hFb⟩ := exists_contDiffOn_extension J hΨ hjet hU₁ hU₂ hΓ₁ hΓ₂ hs₀ hs₀ρ h₁ h₂
  have hFd := fun z hz => fderiv_eq_of_extension J hF hFb (z := z) hz
  set C : Set 𝔼 := {z | τ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ'}
  have hCb : C ⊆ band τ ρ := fun z hz => ⟨hz.1, hz.2.trans_lt hρ'⟩
  have hCO : C ⊆ openShell (τ / 2) ρ := fun z hz => ⟨by linarith [hz.1], hz.2.trans_lt hρ'⟩
  have hCc : IsCompact C := (isCompact_closedBall (0 : 𝔼) ρ').of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun z hz => by simpa using hz.2)
  obtain ⟨W, hWo, hCW, hWO, hWinj, hWD⟩ := exists_open_injOn (isOpen_openShell _ ρ) hCc hCO
    (hF.of_le (by simp)) (fun x hx y hy hxy => hinj (hCb hx) (hCb hy) (by
      rwa [hFb x (hCb hx), hFb y (hCb hy)] at hxy))
    (fun z hz => by rw [hFd z (hCb hz)]; exact hD z (hCb hz))
  exact ⟨F, W, hWo, hCW, hWO, hF.mono hWO, hWinj, hWD, fun z hz => ⟨hFb z hz, hFd z hz⟩⟩

end Extension

end MathlibExt.Analysis.Scattering.LimitLevelSmooth3D
