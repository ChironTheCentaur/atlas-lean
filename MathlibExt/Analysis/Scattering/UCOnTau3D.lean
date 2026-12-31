/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlueCapsWeak3D
public import MathlibExt.Analysis.Scattering.TauChartFamily3D

/-!
# Unique continuation on each `Ω_τ` (tensor rigidity, plan item UCOnTau)

`TauChartFamily3D.localStepAE_of_cutoff` takes `UCOnAE` as a hypothesis. Here it is proved for
the weak `dsF` of #1691, per level `τ`, from three facts:

* **5e-reg's unique continuation** (`wdsF_uniqueContinuation`), which needs `Ω_τ` open,
  preconnected and inside one chart with a `C²` coframe;
* **extension by `0` beyond `∂M`**: a potential vanishing outside `M` vanishes on the collar
  `Ω_σ \ closure M` of the extended manifold, so the collar clause of the local step holds for
  free (`collar_zero_of_extByZero`);
* **`Ω_τ` connected**: for the spherical shell of #1624 (`x̃ = ‖z‖` on `‖z‖ < R`), `Ω_τ` is the
  open annulus `τ < ‖z‖ < R`, which is connected (`isPreconnected_annulus`).

A weak field is a pair `(v, Dv)` of frame components and their weak gradients (`WField`). The weak
`d^s` is additive (`wds_add`), admissibility is closed under subtraction (`AdmOn.sub`), and a
weak gradient vanishes a.e. where its field does (`weakGrad_ae_zero`), so `UCOnAE` holds with the
whole pair vanishing (`ucOnTau`). `ucOnTau_shell` is the shell instance, and
`collar_shell_nonempty` gives the nonempty open collar there.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UCOnTau3D

open Set MeasureTheory Filter
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart Vec3C Sym6 toSym6)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.GlueCapsWeak3D
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.TauChartFamily3D

/-! ## Weak fields -/

/-- A weak field at a point: frame components and their weak gradients. -/
abbrev WField := Vec3C × (Fin 3 → E3 →L[ℝ] ℂ)

variable (ch : ScatChart)

/-- The weak `dsF` of a weak field. -/
def wds (F : ℝ) (w : E3 → WField) : E3 → Sym6 :=
  fun z => wdsF ch F (fun y => (w y).1) (fun j y => (w y).2 j) z

/-- Admissible on `U`: locally integrable components and gradients, related weakly. -/
def AdmOn (U : Set E3) (w : E3 → WField) : Prop :=
  ∀ j, LocallyIntegrableOn (fun z => (w z).1 j) U ∧ LocallyIntegrableOn (fun z => (w z).2 j) U ∧
    HasWeakGradOn (fun z => (w z).1 j) (fun z => (w z).2 j) U

/-- The weak `d^s` is additive. -/
theorem wds_add (F : ℝ) (u w : E3 → WField) : wds ch F (u + w) = wds ch F u + wds ch F w := by
  funext z
  have h := wdsF_sub (ch := ch) F (fun y => ((u + w) y).1) (fun y => (w y).1)
    (fun j y => ((u + w) y).2 j) (fun j y => (w y).2 j) z
  have e1 : ((fun y => ((u + w) y).1) - fun y => (w y).1) = fun y => (u y).1 := by
    funext y; simp
  have e2 : ((fun j y => ((u + w) y).2 j) - fun j y => (w y).2 j) = fun j y => (u y).2 j := by
    funext j y; simp
  rw [e1, e2] at h
  simp only [wds, Pi.add_apply]
  rw [h]; abel

variable {ch}

/-- Admissibility is closed under subtraction. -/
theorem AdmOn.sub {U : Set E3} {u w : E3 → WField} (hu : AdmOn U u) (hw : AdmOn U w) :
    AdmOn U (u - w) := fun j => by
  obtain ⟨a₁, b₁, c₁⟩ := hu j
  obtain ⟨a₂, b₂, c₂⟩ := hw j
  have e1 : (fun z => ((u - w) z).1 j) = fun z => (u z).1 j - (w z).1 j := by funext z; simp
  have e2 : (fun z => ((u - w) z).2 j) = fun z => (u z).2 j - (w z).2 j := by funext z; simp
  rw [e1, e2]
  exact ⟨a₁.sub a₂, b₁.sub b₂, HasWeakGradOn.sub' c₁ c₂ a₁ a₂ b₁ b₂⟩

/-- Admissibility passes to subsets. -/
theorem AdmOn.mono {U V : Set E3} {w : E3 → WField} (hw : AdmOn U w) (hVU : V ⊆ U) :
    AdmOn V w := fun j => by
  obtain ⟨a, b, c⟩ := hw j
  exact ⟨a.mono_set hVU, b.mono_set hVU, fun ψ h1 h2 h3 => c ψ h1 h2 (h3.trans hVU)⟩

/-- **A weak gradient vanishes a.e. where its field does.** -/
theorem weakGrad_ae_zero {U : Set E3} (hU : IsOpen U) {w : E3 → ℂ} {G : E3 → E3 →L[ℝ] ℂ}
    (hG : LocallyIntegrableOn G U) (hwG : HasWeakGradOn w G U)
    (hw0 : ∀ᵐ x, x ∈ U → w x = 0) : ∀ᵐ x, x ∈ U → G x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG fun g hg hgc hgs => ?_
  refine ContinuousLinearMap.ext fun u => ?_
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hI : Integrable fun x => g x • G x := integrable_smul_of_tsupport hg1.continuous hgc hgs hG
  rw [ContinuousLinearMap.integral_apply hI]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
  rw [← neg_neg (∫ x, g x • G x u), ← hwG g hg hgc hgs u, neg_eq_zero]
  refine integral_eq_zero_of_ae (hw0.mono fun x hx => ?_)
  by_cases hxU : x ∈ U
  · simp [hx hxU]
  · have : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxU (hgs h)
    simp [this]

/-! ## UCOnTau -/

/-- **UCOnTau.** If `Ω_τ` is open, preconnected and inside one chart with a `C²` coframe, and `C`
is a nonempty open subset of `Ω_τ` (the collar), then the weak `d^s` has unique continuation on
`Ω_τ` from `C`: every field admissible on a set containing `Ω_τ`, with `d^s u = 0` a.e. on `Ω_τ`
and `u = 0` a.e. on `C`, has `u = 0` (field and gradient) a.e. on `Ω_τ`. -/
theorem ucOnTau {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {Ut : Set E3} {xt : E3 → ℝ} {τ F : ℝ}
    {C : Set E3} (hU : IsOpen (Omega xt τ)) (hUr : Omega xt τ ⊆ ch.region)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) (Omega xt τ)) (hθ : IsCoframe ch θ (Omega xt τ))
    (hUc : IsPreconnected (Omega xt τ)) (hUt : Omega xt τ ⊆ Ut)
    (hCo : IsOpen C) (hCU : C ⊆ Omega xt τ) (hCne : C.Nonempty) :
    UCOnAE volume xt (wds ch F) (AdmOn Ut) τ C := by
  intro u hu hd hc
  have hu' := hu.mono hUt
  have hd' : ∀ᵐ z ∂volume.restrict (Omega xt τ),
      wdsF ch F (fun y => (u y).1) (fun j y => (u y).2 j) z = 0 :=
    (ae_restrict_iff' hU.measurableSet).2 hd
  have hc' : ∀ᵐ z ∂volume.restrict C, (fun y => (u y).1) z = 0 :=
    (ae_restrict_iff' hCo.measurableSet).2 (hc.mono fun z h hz => by simp [h hz])
  have h1 := wdsF_uniqueContinuation (F := F) (v := fun y => (u y).1)
    (Dv := fun j y => (u y).2 j) (hU := hU) (hUr := hUr) (hθc := hθc)
    (hv := fun j => (hu' j).1) (hD := fun j => (hu' j).2.1) (hvD := fun j => (hu' j).2.2)
    hθ hUc hd' hCo hCU hCne hc'
  have h1' := (ae_restrict_iff' hU.measurableSet).1 h1
  have h2 : ∀ j, ∀ᵐ z, z ∈ Omega xt τ → (u z).2 j = 0 := fun j =>
    weakGrad_ae_zero hU (hu' j).2.1 (hu' j).2.2 (h1'.mono fun z h hz => by simp [h hz])
  rw [← ae_all_iff] at h2
  filter_upwards [h1', h2] with z ha hb hz
  exact Prod.ext (ha hz) (funext fun j => hb j hz)

/-! ## Extension by zero beyond `∂M` -/

/-- **The collar clause from extension by `0`.** A field vanishing a.e. outside `M` vanishes a.e.
on the collar `Ω_σ \ closure M` of the extended manifold. -/
theorem collar_zero_of_extByZero {Mset : Set E3} {xt : E3 → ℝ} {σ : ℝ} {w : E3 → WField}
    (hw : ∀ᵐ z, z ∉ Mset → w z = 0) : ∀ᵐ z, z ∈ Omega xt σ \ closure Mset → w z = 0 :=
  hw.mono fun _ h hz => h fun hm => hz.2 (subset_closure hm)

/-- The collar `Ω_σ \ closure M` is open when `Ω_σ` is, and lies in `Ω_σ`. -/
theorem collar_isOpen {Mset : Set E3} {xt : E3 → ℝ} {σ : ℝ} (h : IsOpen (Omega xt σ)) :
    IsOpen (Omega xt σ \ closure Mset) :=
  h.sdiff isClosed_closure

/-! ## The spherical shell of #1624: `Ω_τ` is an annulus, hence connected -/

/-- **An open annulus in `ℝ³` is preconnected**: the image of `(a, b) × S²` under `(r, u) ↦ r u`. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : E3 | a < ‖z‖ ∧ ‖z‖ < b} := by
  have hS : IsPreconnected (Metric.sphere (0 : E3) 1) := by
    refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hP := (isPreconnected_Ioo (a := a) (b := b)).prod hS
  have himg : (fun p : ℝ × E3 => p.1 • p.2) '' (Ioo a b ×ˢ Metric.sphere (0 : E3) 1) =
      {z : E3 | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
      simp only [mem_ofPred_eq, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr
    · rintro ⟨h1, h2⟩
      have hz : 0 < ‖z‖ := lt_of_le_of_lt ha h1
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hz.ne']
      · simp [smul_smul, hz.ne']
  rw [← himg]
  exact hP.image _ (continuous_fst.smul continuous_snd).continuousOn

/-- The shell's boundary defining function: `‖z‖` on `‖z‖ < R`, `0` outside. -/
def shellXt (R : ℝ) (z : E3) : ℝ := if ‖z‖ < R then ‖z‖ else 0

/-- For `0 ≤ τ`, `Ω_τ` of the shell is the annulus `τ < ‖z‖ < R`. -/
theorem omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) :
    Omega (shellXt R) τ = {z : E3 | τ < ‖z‖ ∧ ‖z‖ < R} := by
  ext z
  simp only [Omega, shellXt, mem_ofPred_eq]
  split_ifs with h
  · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 hτ), fun h' => absurd h'.2 h⟩

theorem isOpen_omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) : IsOpen (Omega (shellXt R) τ) := by
  rw [omega_shell hτ]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_omega_shell {R τ : ℝ} (hτ : 0 ≤ τ) :
    IsPreconnected (Omega (shellXt R) τ) := by
  rw [omega_shell hτ]; exact isPreconnected_annulus hτ

/-- **The collar of the shell is nonempty.** With `M` inside the closed ball of radius `R₀ < R`,
for `0 ≤ σ < R` the collar `Ω_σ \ closure M` contains points of norm in `(max σ R₀, R)`. -/
theorem collar_shell_nonempty {R R₀ σ : ℝ} {Mset : Set E3} (hM : Mset ⊆ Metric.closedBall 0 R₀)
    (hσ : 0 ≤ σ) (hσR : σ < R) (hR₀ : R₀ < R) :
    (Omega (shellXt R) σ \ closure Mset).Nonempty := by
  set t := (max σ R₀ + R) / 2
  have ht1 : max σ R₀ < t := by have := max_lt hσR hR₀; simp only [t]; linarith
  have ht2 : t < R := by have := max_lt hσR hR₀; simp only [t]; linarith
  have ht0 : 0 ≤ t := le_trans hσ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht1))
  obtain ⟨u, hu⟩ : ∃ u : E3, ‖u‖ = 1 := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩; simp
  refine ⟨t • u, ?_, ?_⟩
  · rw [omega_shell hσ]
    simp only [mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) ht1, ht2⟩
  · intro hc
    have := (Metric.isClosed_closedBall.closure_subset_iff.2 hM) hc
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht0] at this
    linarith [le_max_right σ R₀]

/-- **UCOnTau on the shell.** On the shell of #1624 with `0 ≤ τ < σ < R`, `M ⊆ closedBall 0 R₀`,
`R₀ < R`, and a `C²` coframe on `Ω_τ ⊆ region`, the weak `d^s` has unique continuation on `Ω_τ`
from the collar `Ω_σ \ closure M`. -/
theorem ucOnTau_shell {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {Ut Mset : Set E3} {R R₀ τ σ F : ℝ}
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσR : σ < R) (hR₀ : R₀ < R)
    (hM : Mset ⊆ Metric.closedBall 0 R₀) (hUr : Omega (shellXt R) τ ⊆ ch.region)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) (Omega (shellXt R) τ))
    (hθ : IsCoframe ch θ (Omega (shellXt R) τ)) (hUt : Omega (shellXt R) τ ⊆ Ut) :
    UCOnAE volume (shellXt R) (wds ch F) (AdmOn Ut) τ (Omega (shellXt R) σ \ closure Mset) :=
  ucOnTau (isOpen_omega_shell hτ) hUr hθc hθ (isPreconnected_omega_shell hτ) hUt
    (collar_isOpen (isOpen_omega_shell (hτ.trans hτσ.le)))
    (sdiff_subset.trans (Omega_anti _ hτσ.le))
    (collar_shell_nonempty hM (hτ.trans hτσ.le) hσR hR₀)

end MathlibExt.Analysis.Scattering.UCOnTau3D
