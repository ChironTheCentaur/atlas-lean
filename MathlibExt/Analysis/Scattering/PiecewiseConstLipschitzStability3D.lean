/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-!
# Lipschitz Stability from Finitely Many Measurements for Piecewise-Constant Conductivities (AH68S)

Let `lab : R3 → Fin n` be a known measurable partition of `Q_L` into `n` pieces, and let the
conductivity be `σ(lab x)` for an unknown value vector `σ ∈ [a, b]ⁿ` (`0 < a ≤ b`). We prove that
the weak `H¹(Q_L)` Dirichlet-to-Neumann form of `AH64` determines `σ` Lipschitz-stably from
**finitely many** boundary measurements: there are finitely many `C²` boundary potentials `G` and
`c > 0` with
`c · ‖σ - τ‖_∞ ≤ ∑_{g ∈ G} |⟨Λ_σ g, g⟩ - ⟨Λ_τ g, g⟩|` for all `σ, τ ∈ [a, b]ⁿ`.

1. **Section 1 — Abstract compactness step.** `exists_finset_lipschitz_of_sandwich`: a sandwich of
   the data differences by a continuous, positively homogeneous form, plus a pointwise positivity
   condition, yields a finite probe set and a Lipschitz constant (Harrach 2019, Lemmas 2.9–2.10 and
   the proof of Theorem 2.4).
2. **Section 2 — Piecewise-constant fields, the monotonicity sandwich and continuity.** The exact
   energy-gap identity of `AH64` (`weakAnisoDtNPairingMeas_sub_eq_of_le`, which needs no ordering)
   gives `D σ (σ - τ) g ≤ ⟨(Λ_σ - Λ_τ) g, g⟩ ≤ D τ (σ - τ) g` with
   `D σ κ g = ∑ⱼ κⱼ ∫_{lab = j} |∇u_σ^g|²`. No Fréchet derivative is needed. Continuity of `D` in
   `σ` comes from the dominated-convergence theorem of `AH64`.
3. **Section 3 — Boundary monotonicity.** `linf_bdry_iso_value_le_of_dtn_le`: if
   `⟨Λ_{A₁} g, g⟩ ≤ ⟨Λ_{A₂} g, g⟩` for all `C²` potentials `g` and `A₁, A₂` have isotropic essential
   limits `a₁, a₂` at a point of the open bottom face, then `a₁ ≤ a₂`. This reuses the `L∞`
   boundary energy asymptotics of `AH68` (`linf_bdry_energy_asymp_3D_H1`).
4. **Section 4 — Stability theorems.**
   - `pc_lipschitz_stability_of_definite`: for ANY measurable partition, Lipschitz stability from
     finitely many measurements follows from Harrach's definiteness property (Lemma 2.11 of
     Harrach 2019, there proved with localized potentials), stated as the named hypothesis
     `HarrachDefinite`.
   - `pc_lipschitz_stability_bottom_patches_3D_H1`: UNCONDITIONAL Lipschitz stability from finitely
     many measurements when every piece contains a patch of the open bottom face `{x₂ = -L/2}`
     (for instance vertical columns or slabs). The definiteness property is proved here from
     Section 3, without localized potentials.
   - Uniqueness corollaries and an explicit two-piece witness (the cube split by `x₀ = 0`).

**Scope.** The partition is known and the conductivity is isotropic and piecewise constant. The
finite set `G` and the constant `c` are obtained by compactness and are not explicit. Partitions
with interior pieces that do not reach the bottom face are covered only through `HarrachDefinite`.

**Attribution.** B. Harrach, *Uniqueness and Lipschitz stability in electrical impedance tomography
with finitely many electrodes*, Inverse Problems 35 (2019) 024005, Theorems 2.3–2.4 and
Lemmas 2.6, 2.9–2.11; G. Alessandrini and S. Vessella, *Lipschitz stability for the inverse
conductivity problem*, Adv. in Appl. Math. 35 (2005) 207–241; the boundary probes are those of
`AH52`/`AH68` (Kohn–Vogelius / Sylvester–Uhlmann boundary determination).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-! ## Section 1: Abstract compactness step -/

section Abstract

/-- **Abstract Harrach compactness step (finitely many measurements).** Let `Q σ g` be data indexed
by a parameter `σ` in a compact set `K` and a probe `g`, and let `D σ κ g` be a form, positively
homogeneous in the direction `κ` and jointly continuous in `(σ, κ)`, which sandwiches the data
differences: `D σ (σ - τ) g ≤ Q σ g - Q τ g ≤ D τ (σ - τ) g`. If for every pair `σ, τ ∈ K` and
unit direction `κ` some probe gives `D σ κ g > 0` or `D τ κ g < 0`, then FINITELY many probes `G`
already give a Lipschitz lower bound `c ‖σ - τ‖ ≤ ∑_{g ∈ G} |Q σ g - Q τ g|` on `K`. -/
theorem exists_finset_lipschitz_of_sandwich {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (Q : E → ι → ℝ) (D : E → E → ι → ℝ)
    (hD_cont : ∀ g, Continuous fun p : E × E => D p.1 p.2 g)
    (hD_smul : ∀ σ κ g, ∀ t : ℝ, 0 < t → D σ (t • κ) g = t * D σ κ g)
    (hsand : ∀ σ ∈ K, ∀ τ ∈ K, ∀ g,
      D σ (σ - τ) g ≤ Q σ g - Q τ g ∧ Q σ g - Q τ g ≤ D τ (σ - τ) g)
    (hpos : ∀ σ ∈ K, ∀ τ ∈ K, ∀ κ : E, ‖κ‖ = 1 → ∃ g, 0 < D σ κ g ∨ D τ κ g < 0) :
    ∃ G : Finset ι, ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ K, ∀ τ ∈ K,
      c * ‖σ - τ‖ ≤ ∑ g ∈ G, |Q σ g - Q τ g| := by
  set S : Set E := Metric.sphere 0 1
  set M : Set (E × E × E) := K ×ˢ K ×ˢ S
  have hM : IsCompact M := hK.prod (hK.prod (isCompact_sphere 0 1))
  set f : ι → E × E × E → ℝ := fun g p => max (D p.1 p.2.2 g) (-D p.2.1 p.2.2 g)
  have hf : ∀ g, Continuous (f g) := fun g => by
    have h1 : Continuous fun p : E × E × E => D p.1 p.2.2 g :=
      (hD_cont g).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have h2 : Continuous fun p : E × E × E => D p.2.1 p.2.2 g :=
      (hD_cont g).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))
    exact h1.max h2.neg
  have hcover : M ⊆ ⋃ g, {p | 0 < f g p} := by
    rintro ⟨σ, τ, κ⟩ ⟨hσ, hτ, hκ⟩
    have hκ1 : ‖κ‖ = 1 := mem_sphere_zero_iff_norm.mp hκ
    obtain ⟨g, hg⟩ := hpos σ hσ τ hτ κ hκ1
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    change 0 < max (D σ κ g) (-D τ κ g)
    rcases hg with hg | hg
    · exact lt_max_of_lt_left hg
    · exact lt_max_of_lt_right (by linarith)
  obtain ⟨G, hG⟩ := hM.elim_finite_subcover (fun g => {p | 0 < f g p})
    (fun g => isOpen_lt continuous_const (hf g)) hcover
  set φ : E × E × E → ℝ := fun p => ∑ g ∈ G, max (f g p) 0
  have hφc : Continuous φ := continuous_finsetSum _ fun g _ => (hf g).max continuous_const
  have hφpos : ∀ p ∈ M, 0 < φ p := fun p hp => by
    obtain ⟨g, hgG, hg⟩ := Set.mem_iUnion₂.mp (hG hp)
    have hle : max (f g p) 0 ≤ φ p :=
      Finset.single_le_sum (f := fun g => max (f g p) 0) (fun _ _ => le_max_right _ _) hgG
    exact lt_of_lt_of_le (lt_max_of_lt_left hg) hle
  by_cases hMne : M.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hM.exists_isMinOn hMne hφc.continuousOn
    refine ⟨G, φ p₀, hφpos p₀ hp₀, fun σ hσ τ hτ => ?_⟩
    by_cases hst : σ = τ
    · subst hst; simp
    have hn : 0 < ‖σ - τ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
    set κ : E := ‖σ - τ‖⁻¹ • (σ - τ)
    have hκ : ‖κ‖ = 1 := by
      simp only [κ, norm_smul, norm_inv, norm_norm]; field_simp
    have hdecomp : σ - τ = ‖σ - τ‖ • κ := by
      simp only [κ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hpM : (σ, τ, κ) ∈ M := ⟨hσ, hτ, mem_sphere_zero_iff_norm.mpr hκ⟩
    have hφ := hmin hpM
    have hterm : ∀ g, ‖σ - τ‖ * max (f g (σ, τ, κ)) 0 ≤ |Q σ g - Q τ g| := fun g => by
      obtain ⟨h1, h2⟩ := hsand σ hσ τ hτ g
      rw [hdecomp, hD_smul _ _ _ _ hn] at h1 h2
      change ‖σ - τ‖ * max (max (D σ κ g) (-D τ κ g)) 0 ≤ _
      rw [mul_max_of_nonneg _ _ hn.le, mul_max_of_nonneg _ _ hn.le, mul_zero]
      refine max_le (max_le ?_ ?_) (abs_nonneg _)
      · exact h1.trans (le_abs_self _)
      · rw [mul_neg]; exact (neg_le_neg h2).trans (neg_le_abs _)
    calc φ p₀ * ‖σ - τ‖ ≤ φ (σ, τ, κ) * ‖σ - τ‖ := mul_le_mul_of_nonneg_right hφ hn.le
      _ = ∑ g ∈ G, ‖σ - τ‖ * max (f g (σ, τ, κ)) 0 := by
          simp only [φ, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ g ∈ G, |Q σ g - Q τ g| := Finset.sum_le_sum fun g _ => hterm g
  · refine ⟨G, 1, one_pos, fun σ hσ τ hτ => ?_⟩
    by_cases hst : σ = τ
    · subst hst; simp
    exfalso; apply hMne
    have hn : 0 < ‖σ - τ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
    refine ⟨(σ, τ, ‖σ - τ‖⁻¹ • (σ - τ)), hσ, hτ, ?_⟩
    simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    field_simp

end Abstract

/-! ## Section 2: Piecewise-constant fields, the monotonicity sandwich and continuity -/

section PiecewiseConstant

variable {n : ℕ}

/-- `C²` boundary potentials, the probes of the measurement set. -/
abbrev C2Fun : Type := {g : R3 → ℝ // ContDiff ℝ 2 g}

/-- The `H¹(Q_L)` element of a `C²` boundary potential. -/
noncomputable def c2H1 (L : ℝ) (hL : 0 < L) (g : C2Fun) : H1Box3 L :=
  embH1 L hL g.1 (g.2.of_le (by norm_num))

/-- Clamp of a value vector into `[lo, hi]`. -/
noncomputable def clampVec (lo hi : ℝ) (σ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => max lo (min hi (σ j))

theorem clampVec_mem {lo hi : ℝ} (hlh : lo ≤ hi) (σ : Fin n → ℝ) (j : Fin n) :
    lo ≤ clampVec lo hi σ j ∧ clampVec lo hi σ j ≤ hi :=
  ⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩

theorem clampVec_eq_of_mem {lo hi : ℝ} {σ : Fin n → ℝ} (h : ∀ j, lo ≤ σ j ∧ σ j ≤ hi) :
    clampVec lo hi σ = σ := by
  funext j; simp [clampVec, min_eq_right (h j).2, max_eq_right (h j).1]

theorem continuous_clampVec (lo hi : ℝ) : Continuous (clampVec (n := n) lo hi) :=
  continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))

/-- The piecewise-constant isotropic conductivity field `x ↦ σ(lab x) · I₃`. -/
noncomputable def pcField (lab : R3 → Fin n) (σ : Fin n → ℝ) : AnisoMatR 3 :=
  isoMat3 fun x => σ (lab x)

theorem measurable_comp_label {lab : R3 → Fin n} (hlab : Measurable lab) (c : Fin n → ℝ) :
    Measurable fun x => c (lab x) :=
  (measurable_of_countable c).comp hlab

theorem isMeasurableAnisoElliptic_pcField {L lo hi : ℝ} {lab : R3 → Fin n} (hlab : Measurable lab)
    {σ : Fin n → ℝ} (h : ∀ j, lo ≤ σ j ∧ σ j ≤ hi) :
    IsMeasurableAnisoElliptic L lo hi (pcField lab σ) :=
  isMeasurableAnisoElliptic_isoMat3 (measurable_comp_label hlab σ).aestronglyMeasurable
    (Eventually.of_forall fun x => h (lab x))

/-- Weak Dirichlet lifts and DtN pairings do not depend on the ellipticity constants used. -/
theorem weakAnisoDirichletLiftMeas_indep {L c₁ C₁ c₂ C₂ : ℝ} (hL : 0 < L) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) {A₁ A₂ : AnisoMatR 3} (hE₁ : IsMeasurableAnisoElliptic L c₁ C₁ A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c₂ C₂ A₂) (hA : A₁ = A₂) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc₁ hE₁ g = weakAnisoDirichletLiftMeas hL hc₂ hE₂ g := by
  subst hA
  exact weakAnisoDirichletLiftMeas_unique hL hc₂ hE₂
    (weakAnisoDirichletLiftMeas_sub_mem hL hc₁ hE₁ g)
    (weakAnisoDirichletLiftMeas_harmonic hL hc₁ hE₁ g)

theorem weakAnisoDtNPairingMeas_indep {L c₁ C₁ c₂ C₂ : ℝ} (hL : 0 < L) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) {A₁ A₂ : AnisoMatR 3} (hE₁ : IsMeasurableAnisoElliptic L c₁ C₁ A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c₂ C₂ A₂) (hA : A₁ = A₂) (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc₁ hE₁ g h = weakAnisoDtNPairingMeas hL hc₂ hE₂ g h := by
  unfold weakAnisoDtNPairingMeas
  rw [weakAnisoDirichletLiftMeas_indep hL hc₁ hc₂ hE₁ hE₂ hA, hA]

variable {L lo hi : ℝ} (hL : 0 < L) (hlo : 0 < lo) (hlh : lo ≤ hi) {lab : R3 → Fin n}
  (hlab : Measurable lab)

/-- Weak Dirichlet lift for the clamped piecewise-constant field. -/
noncomputable def pcLift (σ : Fin n → ℝ) (g : H1Box3 L) : H1Box3 L :=
  weakAnisoDirichletLiftMeas hL hlo (isMeasurableAnisoElliptic_pcField (L := L) hlab
    (clampVec_mem hlh σ)) g

/-- The measured data `⟨Λ_σ g, g⟩` for the clamped piecewise-constant field. -/
noncomputable def pcData (σ : Fin n → ℝ) (g : C2Fun) : ℝ :=
  weakAnisoDtNPairingMeas hL hlo (isMeasurableAnisoElliptic_pcField (L := L) hlab
    (clampVec_mem hlh σ)) (c2H1 L hL g) (c2H1 L hL g)

/-- Indicator of the piece `lab = j`. -/
noncomputable def pieceInd (lab : R3 → Fin n) (j : Fin n) : R3 → ℝ :=
  fun x => if lab x = j then 1 else 0

/-- Dirichlet energy of `u` on the piece `lab = j`: `∫_{lab = j} |∇u|²`. -/
noncomputable def pieceEnergy (L : ℝ) (lab : R3 → Fin n) (j : Fin n) (u : H1Box3 L) : ℝ :=
  h1AnisoBilin L (isoMat3 (pieceInd lab j)) u u

/-- The sandwich form `D σ κ g = ∑ⱼ κⱼ ∫_{lab = j} |∇u_σ^g|²` (the DtN Fréchet derivative). -/
noncomputable def pcLinForm (σ κ : Fin n → ℝ) (g : C2Fun) : ℝ :=
  ∑ j, κ j * pieceEnergy L lab j (pcLift hL hlo hlh hlab σ (c2H1 L hL g))

theorem dotProduct_isoMat3_mulVec (γ : R3 → ℝ) (x : R3) (v w : Fin 3 → ℝ) :
    dotProduct v ((isoMat3 γ x).mulVec w) = γ x * dotProduct v w := by
  simp [isoMat3, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

include hL hlab in
/-- Decomposition of the energy form of `σ(lab x) · I₃` into piece energies. -/
theorem h1AnisoBilin_isoMat3_comp_eq_sum (c : Fin n → ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 fun x => c (lab x)) u v =
      ∑ j, c j * h1AnisoBilin L (isoMat3 (pieceInd lab j)) u v := by
  set W : R3 → ℝ := fun x => dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
    (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)
  have hE1 : IsMeasurableAnisoElliptic L 1 1 (isoMat3 fun _ => (1 : ℝ)) :=
    isMeasurableAnisoElliptic_isoMat3 aestronglyMeasurable_const
      (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  have hW : Integrable W (μBox3 L) :=
    (integrable_h1AnisoBilin_integrand_meas hL one_pos hE1 u v).congr
      (Eventually.of_forall fun x => by simp only [dotProduct_isoMat3_mulVec, one_mul, W])
  have hInd : ∀ j, Integrable (fun x => pieceInd lab j x * W x) (μBox3 L) := fun j => by
    have heq : (fun x => pieceInd lab j x * W x) = Set.indicator {x | lab x = j} W := by
      funext x; by_cases h : lab x = j <;> simp [pieceInd, h, Set.indicator]
    rw [heq]; exact hW.indicator (hlab (measurableSet_singleton j))
  unfold h1AnisoBilin
  simp only [dotProduct_isoMat3_mulVec]
  change ∫ x, c (lab x) * W x ∂(μBox3 L) = ∑ j, c j * ∫ x, pieceInd lab j x * W x ∂(μBox3 L)
  calc ∫ x, c (lab x) * W x ∂(μBox3 L)
      = ∫ x, ∑ j, c j * (pieceInd lab j x * W x) ∂(μBox3 L) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [pieceInd, mul_ite, ite_mul]
    _ = ∑ j, ∫ x, c j * (pieceInd lab j x * W x) ∂(μBox3 L) :=
        integral_finsetSum _ fun j _ => (hInd j).const_mul _
    _ = ∑ j, c j * ∫ x, pieceInd lab j x * W x ∂(μBox3 L) := by
        simp only [integral_const_mul]

include hL hlab in
/-- Piece energies are continuous on `H¹(Q_L)`. -/
theorem continuous_pieceEnergy (j : Fin n) : Continuous (pieceEnergy L lab j) := by
  have hm : Measurable (pieceInd lab j) := by
    have : pieceInd lab j = fun x => (fun k : Fin n => if k = j then (1 : ℝ) else 0) (lab x) := rfl
    rw [this]; exact measurable_comp_label hlab (fun k : Fin n => if k = j then (1 : ℝ) else 0)
  have hE₁ : IsMeasurableAnisoElliptic L 1 2 (isoMat3 fun x => 1 + pieceInd lab j x) :=
    isMeasurableAnisoElliptic_isoMat3 (measurable_const.add hm).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        by_cases h : lab x = j <;> norm_num [pieceInd, h])
  have hE₂ : IsMeasurableAnisoElliptic L 1 2 (isoMat3 fun _ => (1 : ℝ)) :=
    isMeasurableAnisoElliptic_isoMat3 aestronglyMeasurable_const
      (Eventually.of_forall fun _ => ⟨le_rfl, by norm_num⟩)
  have hdiff : (fun x => isoMat3 (fun x => 1 + pieceInd lab j x) x - isoMat3 (fun _ => (1 : ℝ)) x) =
      isoMat3 (pieceInd lab j) := by
    funext x; simp [isoMat3, add_smul]
  have hcont : ∀ {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L 1 2 A),
      Continuous fun u : H1Box3 L => h1AnisoBilin L A u u := fun hE => by
    have heq : (fun u : H1Box3 L => h1AnisoBilin L _ u u) =
        fun u => ⟪h1GradLp L u, mulAnisoLpMeas hL one_pos hE (h1GradLp L u)⟫ :=
      funext fun u => h1AnisoBilin_eq_inner_meas hL one_pos hE u u
    rw [heq]
    exact (h1GradLp L).continuous.inner
      ((mulAnisoLpMeas hL one_pos hE).continuous.comp (h1GradLp L).continuous)
  have heq : pieceEnergy L lab j = fun u =>
      h1AnisoBilin L (isoMat3 fun x => 1 + pieceInd lab j x) u u -
      h1AnisoBilin L (isoMat3 fun _ => (1 : ℝ)) u u := by
    funext u
    rw [← h1AnisoBilin_sub_mat_meas hL one_pos hE₁ hE₂, hdiff]; rfl
  rw [heq]; exact (hcont hE₁).sub (hcont hE₂)

/-- The weak Dirichlet lift depends continuously on the value vector `σ`. -/
theorem continuous_pcLift (g : H1Box3 L) :
    Continuous fun σ : Fin n → ℝ => pcLift hL hlo hlh hlab σ g := by
  rw [continuous_iff_seqContinuous]
  intro s σ hs
  refine tendsto_weakAnisoDirichletLiftMeas_of_ae_tendsto hL hlo
    (fun k => isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hlh (s k)))
    (isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hlh σ))
    (Eventually.of_forall fun x i j => ?_) g
  have hc : Tendsto (fun k => clampVec lo hi (s k) (lab x)) atTop
      (𝓝 (clampVec lo hi σ (lab x))) :=
    ((continuous_apply (lab x)).comp (continuous_clampVec lo hi)).continuousAt.tendsto.comp hs
  simp only [pcField, isoMat3_apply]
  by_cases hij : i = j
  · simpa [hij] using hc
  · simp [hij]

theorem continuous_pcLinForm (g : C2Fun) :
    Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => pcLinForm hL hlo hlh hlab p.1 p.2 g :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_snd).mul
    ((continuous_pieceEnergy hL hlab j).comp
      ((continuous_pcLift hL hlo hlh hlab (c2H1 L hL g)).comp continuous_fst))

theorem pcLinForm_smul (σ κ : Fin n → ℝ) (g : C2Fun) (t : ℝ) :
    pcLinForm hL hlo hlh hlab σ (t • κ) g = t * pcLinForm hL hlo hlh hlab σ κ g := by
  simp only [pcLinForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pcLinForm_neg (σ κ : Fin n → ℝ) (g : C2Fun) :
    pcLinForm hL hlo hlh hlab σ (-κ) g = -pcLinForm hL hlo hlh hlab σ κ g := by
  simp only [pcLinForm, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- One half of the monotonicity sandwich: `⟨(Λ_σ - Λ_τ) g, g⟩ ≥ D σ (σ - τ) g`. -/
theorem pcLinForm_le_pcData_sub {σ τ : Fin n → ℝ} (hσ : ∀ j, lo ≤ σ j ∧ σ j ≤ hi)
    (hτ : ∀ j, lo ≤ τ j ∧ τ j ≤ hi) (g : C2Fun) :
    pcLinForm hL hlo hlh hlab σ (σ - τ) g ≤
      pcData hL hlo hlh hlab σ g - pcData hL hlo hlh hlab τ g := by
  have hE₁ := isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hlh τ)
  have hE₂ := isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hlh σ)
  have hsplit := weakAnisoDtNPairingMeas_sub_eq_of_le hL hlo hE₁ hE₂ (c2H1 L hL g)
  dsimp only at hsplit
  set u₁ := weakAnisoDirichletLiftMeas hL hlo hE₁ (c2H1 L hL g)
  set u₂ := weakAnisoDirichletLiftMeas hL hlo hE₂ (c2H1 L hL g)
  have hfield : (fun x => pcField lab (clampVec lo hi σ) x - pcField lab (clampVec lo hi τ) x) =
      isoMat3 fun x => (σ - τ) (lab x) := by
    funext x
    simp [pcField, isoMat3, clampVec_eq_of_mem hσ, clampVec_eq_of_mem hτ, sub_smul]
  have hnn : 0 ≤ h1AnisoBilin L (pcField lab (clampVec lo hi τ)) (u₂ - u₁) (u₂ - u₁) :=
    le_trans (mul_nonneg hlo.le (by unfold h1GradNormSq; positivity))
      (h1AnisoBilin_ge_elliptic_meas hL hlo hE₁ (u₂ - u₁))
  have hD : pcLinForm hL hlo hlh hlab σ (σ - τ) g =
      h1AnisoBilin L (fun x => pcField lab (clampVec lo hi σ) x - pcField lab (clampVec lo hi τ) x)
        u₂ u₂ := by
    rw [hfield, h1AnisoBilin_isoMat3_comp_eq_sum hL hlab]; rfl
  rw [hD]
  change _ ≤ weakAnisoDtNPairingMeas hL hlo hE₂ _ _ - weakAnisoDtNPairingMeas hL hlo hE₁ _ _
  linarith

/-- **Monotonicity sandwich** (Harrach 2019, Lemma 2.6, both orders):
`D σ (σ - τ) g ≤ ⟨(Λ_σ - Λ_τ) g, g⟩ ≤ D τ (σ - τ) g`. -/
theorem pcData_sandwich {σ τ : Fin n → ℝ} (hσ : ∀ j, lo ≤ σ j ∧ σ j ≤ hi)
    (hτ : ∀ j, lo ≤ τ j ∧ τ j ≤ hi) (g : C2Fun) :
    pcLinForm hL hlo hlh hlab σ (σ - τ) g ≤
        pcData hL hlo hlh hlab σ g - pcData hL hlo hlh hlab τ g ∧
      pcData hL hlo hlh hlab σ g - pcData hL hlo hlh hlab τ g ≤
        pcLinForm hL hlo hlh hlab τ (σ - τ) g := by
  refine ⟨pcLinForm_le_pcData_sub hL hlo hlh hlab hσ hτ g, ?_⟩
  have h := pcLinForm_le_pcData_sub hL hlo hlh hlab hτ hσ g
  rw [show τ - σ = -(σ - τ) by abel, pcLinForm_neg] at h
  linarith

end PiecewiseConstant

/-! ## Section 3: Boundary monotonicity from the `L∞` boundary energy asymptotics -/

section BoundaryMonotone

/-- **Boundary monotonicity for `L∞` conductivities.** If `⟨Λ_{A₁} g, g⟩ ≤ ⟨Λ_{A₂} g, g⟩` for
every `C²` potential `g`, and `A₁, A₂` have isotropic essential limits `a₁, a₂` at the point
`(x₀, -L/2)` of the open bottom face, then `a₁ ≤ a₂`. -/
theorem linf_bdry_iso_value_le_of_dtn_le {L c_min C_max a₁ a₂ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hlim₁ : HasEssBdryLimit L A₁ (pt3 x₀ (-L / 2)) (a₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlim₂ : HasEssBdryLimit L A₂ (pt3 x₀ (-L / 2)) (a₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hle : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairingMeas hL hc_min hE₁ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL g (hg.of_le (by norm_num))) ≤
        weakAnisoDtNPairingMeas hL hc_min hE₂ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL g (hg.of_le (by norm_num)))) :
    a₁ ≤ a₂ := by
  set ξ : R2 := WithLp.toLp 2 ![1, 0]
  have hξ0 : ξ 0 = 1 := rfl
  have hξ1 : ξ 1 = 0 := rfl
  have hM : ∀ a : ℝ, c_min ≤ a ∧ a ≤ C_max →
      IsAnisoElliptic c_min C_max (fun _ : R3 => a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun a ha =>
    isAnisoElliptic_isoMat3 (γ := fun _ => a) fun _ => ha
  have hQ : ∀ a : ℝ, let M := a • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2 = a := fun a => by
    simp [hξ0, hξ1]
  have hK : ∀ a : ℝ, 0 ≤ a → let M := a • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      roughTanMass * Real.sqrt (M 2 2 * (M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 +
        M 1 1 * ξ 1 ^ 2)) = roughTanMass * a := fun a ha => by
    have h := hQ a; dsimp only at h ⊢
    rw [h]; simp [Real.sqrt_mul_self ha]
  have heik : ∀ a : ℝ, let M := a • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      M 2 2 * (1 : ℝ) ^ 2 = M 0 0 * ξ 0 ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 + M 1 1 * ξ 1 ^ 2 :=
    fun a => by have h := hQ a; dsimp only at h ⊢; rw [h]; simp
  have hn : ∀ a : ℝ, (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 2 = 0 ∧
      (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 2 = 0 := fun a => by simp
  set K₁ := roughTanMass * a₁
  set K₂ := roughTanMass * a₂
  have hε_bound : ∀ ε : ℝ, 0 < ε → K₁ - K₂ ≤
      bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0 := fun ε hε => by
    obtain ⟨δ₁, hδ₁, hcl₁⟩ := hlim₁ ε hε
    obtain ⟨δ₂, hδ₂, hcl₂⟩ := hlim₂ ε hε
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    set r₀ := min (L / 2) (δ / 2)
    have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr₀δ : r₀ ≤ δ / 2 := min_le_right _ _
    set C₀ := roughConstErrC r₀ C_max 1
    set P₀ := roughPdeHinvC L r₀ C_max 1 ‖ξ‖
    set F : ℝ → ℝ := fun s => bdryErr c_min K₁ C₀ P₀ ε s + bdryErr c_min K₂ C₀ P₀ ε s
    have hFc : Continuous F := by
      dsimp only [F]; unfold bdryErr; fun_prop
    have hF0 : F 0 = bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0 := by
      dsimp only [F]; unfold bdryErr; simp
    rw [← hF0]
    have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hFc.continuousAt.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    have hsmall : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t := fun t ht =>
      nhdsWithin_le_nhds (Iio_mem_nhds ht)
    filter_upwards [self_mem_nhdsWithin, hsmall 1 one_pos, hsmall _ (sub_pos.mpr hx0),
      hsmall _ (sub_pos.mpr hx1), hsmall (δ / 4) (by linarith)] with s hs0 hs1 hsx0 hsx1 hsδ
    have hs : 0 < s := hs0
    have h1 := linf_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1.le hc_min hε.le
      (δ := δ₁) (by linarith [min_le_left δ₁ δ₂]) hE₁ (hM a₁ ha₁) (ξ := ξ) (by linarith)
      (by linarith) hcl₁ (hn a₁).1 (hn a₁).2 one_pos (heik a₁)
    have h2 := linf_bdry_energy_asymp_3D_H1 hL hr₀ hr₀L hs hs1.le hc_min hε.le
      (δ := δ₂) (by linarith [min_le_right δ₁ δ₂]) hE₂ (hM a₂ ha₂) (ξ := ξ) (by linarith)
      (by linarith) hcl₂ (hn a₂).1 (hn a₂).2 one_pos (heik a₂)
    have hc := hle _ (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
    have hs' := hle _ (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
    dsimp only at h1 h2
    rw [hK a₁ (hc_min.le.trans ha₁.1)] at h1
    rw [hK a₂ (hc_min.le.trans ha₂.1)] at h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    change K₁ - K₂ ≤ bdryErr c_min K₁ C₀ P₀ ε s + bdryErr c_min K₂ C₀ P₀ ε s
    linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  have hKle : K₁ - K₂ ≤ 0 := by
    set F : ℝ → ℝ := fun ε => bdryErr c_min K₁ 0 0 ε 0 + bdryErr c_min K₂ 0 0 ε 0
    have hFc : Continuous F := by
      dsimp only [F]; unfold bdryErr; fun_prop
    have hF0 : F 0 = 0 := by dsimp only [F]; unfold bdryErr; simp
    rw [← hF0]
    exact ge_of_tendsto (hFc.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto F (𝓝[>] 0) _)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hε_bound ε hε)
  have : roughTanMass * a₁ ≤ roughTanMass * a₂ := by linarith
  exact le_of_mul_le_mul_left this roughTanMass_pos

end BoundaryMonotone

/-! ## Section 4: Lipschitz stability from finitely many measurements -/

section Stability

variable {n : ℕ}

/-- The admissible value vectors `[a, b]ⁿ`. -/
def valueBox (a b : ℝ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc a b

theorem isCompact_valueBox (a b : ℝ) : IsCompact (valueBox (n := n) a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_valueBox {a b : ℝ} {σ : Fin n → ℝ} : σ ∈ valueBox a b ↔ ∀ j, a ≤ σ j ∧ σ j ≤ b := by
  simp only [valueBox, Set.mem_univ_pi, Set.mem_Icc]

/-- **Harrach's definiteness property** (Harrach 2019, Lemma 2.11, there proved from localized
potentials): for every nonzero direction `κ`, either every admissible background `σ` has a probe
with `D σ κ g > 0`, or every admissible background has a probe with `D σ κ g < 0`. -/
def HarrachDefinite {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n}
    (hlab : Measurable lab) : Prop :=
  ∀ κ : Fin n → ℝ, κ ≠ 0 →
    (∀ σ ∈ valueBox a b, ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g) ∨
      (∀ σ ∈ valueBox a b, ∃ g, pcLinForm hL ha hab hlab σ κ g < 0)

/-- **Lipschitz stability from finitely many measurements, from definiteness.** For any measurable
partition with Harrach's definiteness property there are finitely many `C²` boundary potentials
`G` and `c > 0` such that `c ‖σ - τ‖_∞ ≤ ∑_{g ∈ G} |⟨(Λ_σ - Λ_τ) g, g⟩|` on `[a, b]ⁿ`. -/
theorem pc_lipschitz_stability_of_definite {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) (hdef : HarrachDefinite hL ha hab hlab) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ valueBox a b, ∀ τ ∈ valueBox a b,
      c * ‖σ - τ‖ ≤ ∑ g ∈ G, |pcData hL ha hab hlab σ g - pcData hL ha hab hlab τ g| := by
  refine exists_finset_lipschitz_of_sandwich (isCompact_valueBox a b) _ _
    (continuous_pcLinForm hL ha hab hlab) (fun σ κ g t _ => pcLinForm_smul hL ha hab hlab σ κ g t)
    (fun σ hσ τ hτ g => pcData_sandwich hL ha hab hlab (mem_valueBox.mp hσ) (mem_valueBox.mp hτ) g)
    fun σ hσ τ hτ κ hκ => ?_
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ
  rcases hdef κ hκ0 with h | h
  · obtain ⟨g, hg⟩ := h σ hσ; exact ⟨g, Or.inl hg⟩
  · obtain ⟨g, hg⟩ := h τ hτ; exact ⟨g, Or.inr hg⟩

/-- On admissible values the data is the weak DtN form of the unclamped field `σ(lab x) · I₃`, with
any ellipticity constants. -/
theorem pcData_eq {L a b c C : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    {lab : R3 → Fin n} (hlab : Measurable lab) {σ : Fin n → ℝ} (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b)
    (hE : IsMeasurableAnisoElliptic L c C (pcField lab σ)) (g : C2Fun) :
    pcData hL ha hab hlab σ g = weakAnisoDtNPairingMeas hL hc hE (c2H1 L hL g) (c2H1 L hL g) :=
  weakAnisoDtNPairingMeas_indep hL ha hc _ hE (by rw [clampVec_eq_of_mem hσ]) _ _

theorem pcLift_eq {L a b a' b' : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (ha' : 0 < a')
    (hab' : a' ≤ b') {lab : R3 → Fin n} (hlab : Measurable lab) {σ : Fin n → ℝ}
    (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hσ' : ∀ j, a' ≤ σ j ∧ σ j ≤ b') (g : H1Box3 L) :
    pcLift hL ha hab hlab σ g = pcLift hL ha' hab' hlab σ g :=
  weakAnisoDirichletLiftMeas_indep hL ha ha' _ _
    (by rw [clampVec_eq_of_mem hσ, clampVec_eq_of_mem hσ']) g

/-- Essential boundary limit of the piecewise-constant field at a patch of piece `j`. -/
theorem hasEssBdryLimit_pcField {L : ℝ} {lab : R3 → Fin n} {σ : Fin n → ℝ} {p : R3} {j : Fin n}
    {δ : ℝ} (hδ : 0 < δ) (hpatch : ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → lab x = j) :
    HasEssBdryLimit L (pcField lab σ) p (σ j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  hasEssBdryLimit_of_ae_eq hδ (hpatch.mono fun x hx hxp => by simp [pcField, isoMat3, hx hxp])

/-- Piece `j` contains a patch of the open bottom face `{x₂ = -L/2}`. -/
def HasBottomPatch (L : ℝ) (lab : R3 → Fin n) (j : Fin n) : Prop :=
  ∃ x₀ : R2, |x₀ 0| < L / 2 ∧ |x₀ 1| < L / 2 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ x ∂(μBox3 L), ‖x - pt3 x₀ (-L / 2)‖ < δ → lab x = j

/-- **Positivity from a bottom-face patch.** If piece `j` reaches the bottom face and `κⱼ > 0`
(with `|κᵢ| ≤ 1`), every admissible background has a probe with `D σ κ g > 0`. -/
theorem exists_pos_pcLinForm_of_patch {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {j : Fin n} (hpatch : HasBottomPatch L lab j)
    {σ κ : Fin n → ℝ} (hσ : ∀ i, a ≤ σ i ∧ σ i ≤ b) (hκ1 : ∀ i, |κ i| ≤ 1) (hκj : 0 < κ j) :
    ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g := by
  obtain ⟨x₀, hx0, hx1, δ, hδ, hp⟩ := hpatch
  by_contra hneg
  push Not at hneg
  have hlo : 0 < a / 2 := by positivity
  have hlh : a / 2 ≤ 2 * b := by linarith
  set σ' : Fin n → ℝ := σ + (a / 2) • κ
  have hσl : ∀ i, a / 2 ≤ σ i ∧ σ i ≤ 2 * b := fun i =>
    ⟨by linarith [(hσ i).1], by linarith [(hσ i).2]⟩
  have hσ'l : ∀ i, a / 2 ≤ σ' i ∧ σ' i ≤ 2 * b := fun i => by
    have hk := abs_le.mp (hκ1 i)
    have h1 : -(a / 2) ≤ a / 2 * κ i := by nlinarith [hk.1]
    have h2 : a / 2 * κ i ≤ a / 2 := by nlinarith [hk.2]
    simp only [σ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [(hσ i).1, (hσ i).2]
  -- Upper half of the sandwich with roles `(σ', σ)`.
  have hle : ∀ g, pcData hL hlo hlh hlab σ' g ≤ pcData hL hlo hlh hlab σ g := fun g => by
    have h := (pcData_sandwich hL hlo hlh hlab hσ'l hσl g).2
    have hdiff : σ' - σ = (a / 2) • κ := by simp [σ']
    rw [hdiff, pcLinForm_smul] at h
    have hlin : pcLinForm hL hlo hlh hlab σ κ g = pcLinForm hL ha hab hlab σ κ g := by
      unfold pcLinForm
      rw [pcLift_eq hL hlo hlh ha hab hlab hσl hσ]
    rw [hlin] at h
    nlinarith [hneg g]
  have hE₁ := isMeasurableAnisoElliptic_pcField (L := L) hlab hσ'l
  have hE₂ := isMeasurableAnisoElliptic_pcField (L := L) hlab hσl
  have hmono := linf_bdry_iso_value_le_of_dtn_le hL hlo hE₁ hE₂ (hσ'l j) (hσl j) hx0 hx1
    (hasEssBdryLimit_pcField hδ hp) (hasEssBdryLimit_pcField hδ hp) fun g hg => by
      have h := hle ⟨g, hg⟩
      rwa [pcData_eq hL hlo hlh hlo hlab hσ'l hE₁, pcData_eq hL hlo hlh hlo hlab hσl hE₂] at h
  have : σ j + a / 2 * κ j ≤ σ j := by simpa [σ'] using hmono
  nlinarith

/-- **Harrach definiteness for bottom-face partitions**, proved without localized potentials. -/
theorem harrachDefinite_of_bottom_patches {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) (hpatch : ∀ j, HasBottomPatch L lab j) :
    HarrachDefinite hL ha hab hlab := by
  intro κ hκ
  obtain ⟨j, hj⟩ : ∃ j, κ j ≠ 0 := by
    by_contra h; push Not at h; exact hκ (funext h)
  set m := ‖κ‖
  have hm : 0 < m := norm_pos_iff.mpr hκ
  have hbd : ∀ (ν : Fin n → ℝ), ν = m⁻¹ • κ ∨ ν = -(m⁻¹ • κ) → ∀ i, |ν i| ≤ 1 := by
    intro ν hν i
    have hi : |κ i| ≤ m := by
      have := norm_le_pi_norm κ i; rwa [Real.norm_eq_abs] at this
    have hk : |(m⁻¹ • κ) i| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm]
      exact (inv_mul_le_one₀ hm).mpr hi
    rcases hν with rfl | rfl
    · exact hk
    · rwa [Pi.neg_apply, abs_neg]
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · right
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_patch hL ha hab hlab (hpatch j)
      (mem_valueBox.mp hσ) (hbd _ (Or.inr rfl)) (by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hneg))
    refine ⟨g, ?_⟩
    rw [pcLinForm_neg, pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith
  · left
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_patch hL ha hab hlab (hpatch j)
      (mem_valueBox.mp hσ) (hbd _ (Or.inl rfl)) (by
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hm) hpos)
    refine ⟨g, ?_⟩
    rw [pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith

/-- **Unconditional Lipschitz stability from finitely many measurements** for piecewise-constant
conductivities on a known partition whose every piece reaches the open bottom face: there are
finitely many `C²` boundary potentials `G` and `c > 0` with
`c · ‖σ - τ‖_∞ ≤ ∑_{g ∈ G} |⟨Λ_σ g, g⟩ - ⟨Λ_τ g, g⟩|` for all `σ, τ ∈ [a, b]ⁿ`, where `Λ_σ` is the
weak `H¹(Q_L)` DtN form of the field `σ(lab x) · I₃`. -/
theorem pc_lipschitz_stability_bottom_patches_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab)
    (hpatch : ∀ j, HasBottomPatch L lab j) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  obtain ⟨G, c, hc, hstab⟩ := pc_lipschitz_stability_of_definite hL ha hab hlab
    (harrachDefinite_of_bottom_patches hL ha hab hlab hpatch)
  refine ⟨G, c, hc, fun σ τ hσ hτ => ?_⟩
  have h := hstab σ (mem_valueBox.mpr hσ) τ (mem_valueBox.mpr hτ)
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
  rw [pcData_eq hL ha hab ha hlab hσ (isMeasurableAnisoElliptic_pcField hlab hσ),
    pcData_eq hL ha hab ha hlab hτ (isMeasurableAnisoElliptic_pcField hlab hτ)]

/-- **Uniqueness from finitely many measurements:** with the same finite set `G`, equal data
`⟨Λ_σ g, g⟩ = ⟨Λ_τ g, g⟩` for `g ∈ G` forces `σ = τ`. -/
theorem pc_uniqueness_finite_bottom_patches_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab)
    (hpatch : ∀ j, HasBottomPatch L lab j) :
    ∃ G : Finset C2Fun, ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      (∀ g ∈ G,
        weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) =
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)) → σ = τ := by
  obtain ⟨G, c, hc, hstab⟩ := pc_lipschitz_stability_bottom_patches_3D_H1 hL ha hab hlab hpatch
  refine ⟨G, fun σ τ hσ hτ heq => ?_⟩
  have h := hstab σ τ hσ hτ
  rw [Finset.sum_eq_zero fun g hg => by rw [heq g hg, sub_self, abs_zero]] at h
  have hn : ‖σ - τ‖ ≤ 0 := by nlinarith [norm_nonneg (σ - τ)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

/-! ### Witness: the cube split into two halves by the plane `x₀ = 0` -/

/-- Two-piece partition of `Q_L` by the plane `x₀ = 0`. -/
noncomputable def twoHalvesLabel (x : R3) : Fin 2 := if x 0 < 0 then 0 else 1

theorem measurable_twoHalvesLabel : Measurable twoHalvesLabel := by
  unfold twoHalvesLabel
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (by fun_prop) measurable_const

theorem hasBottomPatch_twoHalvesLabel {L : ℝ} (hL : 0 < L) (j : Fin 2) :
    HasBottomPatch L twoHalvesLabel j := by
  have hcoord : ∀ (x : R3) (y : R2), ‖x - pt3 y (-L / 2)‖ < L / 4 → |x 0 - y 0| < L / 4 :=
    fun x y h => by
      have := (PiLp.norm_apply_le (x - pt3 y (-L / 2)) 0).trans_lt h
      simpa [Real.norm_eq_abs] using this
  fin_cases j
  · refine ⟨WithLp.toLp 2 ![-(L / 4), 0], ?_, ?_, L / 4, by positivity,
      Eventually.of_forall fun x hx => ?_⟩
    · simp [abs_of_pos (show (0 : ℝ) < L / 4 by positivity)]; linarith
    · simp; linarith
    · have h := abs_lt.mp (hcoord x _ hx)
      simp only [Matrix.cons_val_zero] at h
      have hx0 : x 0 < 0 := by linarith [h.2]
      simp [twoHalvesLabel, hx0]
  · refine ⟨WithLp.toLp 2 ![L / 4, 0], ?_, ?_, L / 4, by positivity,
      Eventually.of_forall fun x hx => ?_⟩
    · simp [abs_of_pos (show 0 < L / 4 by positivity)]; linarith
    · simp; linarith
    · have h := abs_lt.mp (hcoord x _ hx)
      simp only [Matrix.cons_val_zero] at h
      have hx0 : ¬ x 0 < 0 := by linarith [h.1]
      simp [twoHalvesLabel, hx0]

/-- **Witness:** for the cube split into two halves, conductivities with values in `[a, b]` on the
two halves are Lipschitz-stably determined by finitely many DtN measurements. -/
theorem twoHalves_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) measurable_twoHalvesLabel hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) measurable_twoHalvesLabel hτ)
            (c2H1 L hL g) (c2H1 L hL g)| :=
  pc_lipschitz_stability_bottom_patches_3D_H1 hL ha hab measurable_twoHalvesLabel
    (hasBottomPatch_twoHalvesLabel hL)

/-- The two-halves field is genuinely discontinuous when the two values differ. -/
theorem pcField_twoHalves_apply {σ : Fin 2 → ℝ} (x : R3) :
    pcField twoHalvesLabel σ x =
      (if x 0 < 0 then σ 0 else σ 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  change σ (twoHalvesLabel x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = _
  unfold twoHalvesLabel
  split_ifs <;> rfl

end Stability

end MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D
