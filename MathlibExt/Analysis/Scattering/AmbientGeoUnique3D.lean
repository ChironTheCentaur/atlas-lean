/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeneralFamily3D

/-!
# Uniqueness of geodesics, and the flow laws of `AmbientGeo`

* `curve_unique_Ioo`: two solutions of `f' = F f` for a `C¹` field `F` on a finite-dimensional
  space that agree at one time of an open interval agree on all of it (Lipschitz on a closed ball
  holding both curves over a compact subinterval, then `ODE_solution_unique_of_mem_Icc`).
* `geod_unique`: the same for the geodesic equation `Y' = V`, `V' = -Γ^G(Y)(V, V)` of a `C²`
  positive metric `G` (the spray `(p, v) ↦ (v, -Γ(p)(v, v))` is `C¹`).
* `AmbientGeo.add`, `AmbientGeo.smul`: for ANY `A : AmbientGeo G` of such a `G`, restarting at
  time `s` is the time shift and scaling the launch velocity by `k` is the time rescaling by `k`.
* `gl_restart`: the family form: a launch `(z', λ', θ')` at `Ψ z' = gl z λ θ s` with
  `uvec z' λ' θ' = κ • gv z λ θ s` runs `gl z' λ' θ' t = gl z λ θ (s + κ t)`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap

noncomputable section

namespace MathlibExt.Analysis.Scattering.AmbientGeoUnique3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (chrMap)
open MathlibExt.Analysis.Scattering.GeneralFamily3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)

/-- **Local uniqueness for a `C¹` field**, on an open interval. -/
theorem curve_unique_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X → X} (hF : ContDiff ℝ 1 F) {f g : ℝ → X} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (F (g t)) t) (h : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  intro t' ht'
  have hl := lt_min ht'.1 ht₀.1
  have hl1 := min_le_left t' t₀
  have hl2 := min_le_right t' t₀
  have hu := max_lt ht'.2 ht₀.2
  have hu1 := le_max_left t' t₀
  have hu2 := le_max_right t' t₀
  obtain ⟨a', ha1, ha2, ha3⟩ : ∃ a', a < a' ∧ a' < t' ∧ a' < t₀ :=
    ⟨(a + min t' t₀) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨b', hb1, hb2, hb3⟩ : ∃ b', b' < b ∧ t' < b' ∧ t₀ < b' :=
    ⟨(max t' t₀ + b) / 2, by linarith, by linarith, by linarith⟩
  have hsub : Icc a' b' ⊆ Ioo a b := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcf : ContinuousOn f (Icc a' b') := fun r hr =>
    (hf r (hsub hr)).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Icc a' b') := fun r hr =>
    (hg r (hsub hr)).continuousAt.continuousWithinAt
  have hK : IsCompact (f '' Icc a' b' ∪ g '' Icc a' b') :=
    (isCompact_Icc.image_of_continuousOn hcf).union (isCompact_Icc.image_of_continuousOn hcg)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨K, hLip⟩ := (hF.contDiffOn (s := closedBall (0 : X) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => closedBall 0 R)
    (K := K) (fun _ _ => hLip) ⟨ha3, hb3⟩ hcf (fun r hr => hf r (hsub (Ioo_subset_Icc_self hr)))
    (fun r hr => hR (Or.inl ⟨r, Ioo_subset_Icc_self hr, rfl⟩)) hcg
    (fun r hr => hg r (hsub (Ioo_subset_Icc_self hr)))
    (fun r hr => hR (Or.inr ⟨r, Ioo_subset_Icc_self hr, rfl⟩)) h
  exact key ⟨ha2.le, hb2.le⟩

/-- **Global uniqueness for a `C¹` field**: two global solutions agreeing once agree. -/
theorem curve_unique_univ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X → X} (hF : ContDiff ℝ 1 F) {f g : ℝ → X} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (F (f t)) t) (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (h : f t₀ = g t₀) : f = g := by
  funext t
  have hA : t ∈ Ioo (-(|t| + |t₀| + 1)) (|t| + |t₀| + 1) := by
    constructor <;>
      [linarith [neg_abs_le t, abs_nonneg t₀]; linarith [le_abs_self t, abs_nonneg t₀]]
  have hB : t₀ ∈ Ioo (-(|t| + |t₀| + 1)) (|t| + |t₀| + 1) := by
    constructor <;>
      [linarith [neg_abs_le t₀, abs_nonneg t]; linarith [le_abs_self t₀, abs_nonneg t]]
  exact curve_unique_Ioo hF hB (fun r _ => hf r) (fun r _ => hg r) h hA

variable {G : Form3D}

/-- `chrMap G` is `C¹` for a `C²` positive metric. -/
lemma contDiff_chrMap (hsm : ContDiff ℝ 2 G) (hpos : ∀ w a, a ≠ 0 → 0 < G w a a) :
    ContDiff ℝ 1 (chrMap G) := by
  unfold chrMap
  refine ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.comp
    (PolarCapScatChart3D.contDiff_chr (n := 1) hsm hpos k i j)

/-- The geodesic spray `(p, v) ↦ (v, -Γ(p)(v, v))`. -/
def spray (G : Form3D) (m : E3 × E3) : E3 × E3 := (m.2, -chrMap G m.1 m.2 m.2)

lemma contDiff_spray (hsm : ContDiff ℝ 2 G) (hpos : ∀ w a, a ≠ 0 → 0 < G w a a) :
    ContDiff ℝ 1 (spray G) := by
  unfold spray
  refine contDiff_snd.prodMk ?_
  exact (((contDiff_chrMap hsm hpos).comp contDiff_fst).clm_apply contDiff_snd).clm_apply
    contDiff_snd |>.neg

lemma hasDerivAt_pair {Y V : ℝ → E3} {t : ℝ} (hY : HasDerivAt Y (V t) t)
    (hV : HasDerivAt V (-chrMap G (Y t) (V t) (V t)) t) :
    HasDerivAt (fun r => (Y r, V r)) (spray G (Y t, V t)) t := hY.prodMk hV

/-- **Uniqueness of geodesics** on an open interval. -/
theorem geod_unique (hsm : ContDiff ℝ 2 G) (hpos : ∀ w a, a ≠ 0 → 0 < G w a a)
    {Y₁ V₁ Y₂ V₂ : ℝ → E3} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (h₁ : ∀ t ∈ Ioo a b, HasDerivAt Y₁ (V₁ t) t ∧
      HasDerivAt V₁ (-chrMap G (Y₁ t) (V₁ t) (V₁ t)) t)
    (h₂ : ∀ t ∈ Ioo a b, HasDerivAt Y₂ (V₂ t) t ∧
      HasDerivAt V₂ (-chrMap G (Y₂ t) (V₂ t) (V₂ t)) t)
    (hY : Y₁ t₀ = Y₂ t₀) (hV : V₁ t₀ = V₂ t₀) :
    EqOn Y₁ Y₂ (Ioo a b) ∧ EqOn V₁ V₂ (Ioo a b) := by
  have key := curve_unique_Ioo (contDiff_spray hsm hpos) (f := fun r => (Y₁ r, V₁ r))
    (g := fun r => (Y₂ r, V₂ r)) ht₀ (fun t ht => hasDerivAt_pair (h₁ t ht).1 (h₁ t ht).2)
    (fun t ht => hasDerivAt_pair (h₂ t ht).1 (h₂ t ht).2) (by simp [hY, hV])
  exact ⟨fun t ht => congrArg Prod.fst (key ht), fun t ht => congrArg Prod.snd (key ht)⟩

namespace AmbientGeo

variable (A : AmbientGeo G) (hsm : ContDiff ℝ 2 G) (hpos : ∀ w a, a ≠ 0 → 0 < G w a a)
include hsm hpos

lemma pair_eq {Y V : ℝ → E3} (hY : ∀ t, HasDerivAt Y (V t) t)
    (hV : ∀ t, HasDerivAt V (-chrMap G (Y t) (V t) (V t)) t) {t₀ : ℝ} :
    (fun r => (Y r, V r)) = fun r => (A.Y (Y t₀) (V t₀) (r - t₀), A.Yd (Y t₀) (V t₀) (r - t₀)) := by
  refine curve_unique_univ (contDiff_spray hsm hpos) (t₀ := t₀)
    (fun t => hasDerivAt_pair (hY t) (hV t)) (fun t => ?_) ?_
  · have h1 := (A.hasDerivAt_Y (Y t₀) (V t₀) (t - t₀)).comp_sub_const t t₀
    have h2 := (A.hasDerivAt_Yd (Y t₀) (V t₀) (t - t₀)).comp_sub_const t t₀
    exact hasDerivAt_pair (Y := fun r => A.Y (Y t₀) (V t₀) (r - t₀)) h1 h2
  · simp [A.Y_zero, A.Yd_zero]

/-- **Restart = time shift.** -/
theorem add (p u : E3) (s t : ℝ) :
    A.Y (A.Y p u s) (A.Yd p u s) t = A.Y p u (s + t) ∧
      A.Yd (A.Y p u s) (A.Yd p u s) t = A.Yd p u (s + t) := by
  have h := congrFun (pair_eq A hsm hpos (A.hasDerivAt_Y p u) (A.hasDerivAt_Yd p u) (t₀ := s))
    (s + t)
  simp only [add_sub_cancel_left, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **Scaling the velocity = rescaling time.** -/
theorem smul (p u : E3) (k t : ℝ) :
    A.Y p (k • u) t = A.Y p u (k * t) ∧ A.Yd p (k • u) t = k • A.Yd p u (k * t) := by
  have hY : ∀ r, HasDerivAt (fun r => A.Y p u (k * r)) (k • A.Yd p u (k * r)) r := fun r => by
    have h := (A.hasDerivAt_Y p u (k * r)).scomp r ((hasDerivAt_id r).const_mul k)
    rw [mul_one] at h
    exact h
  have hV : ∀ r, HasDerivAt (fun r => k • A.Yd p u (k * r))
      (-chrMap G (A.Y p u (k * r)) (k • A.Yd p u (k * r)) (k • A.Yd p u (k * r))) r := fun r => by
    have h := ((A.hasDerivAt_Yd p u (k * r)).scomp r ((hasDerivAt_id r).const_mul k)).const_smul k
    convert h using 1
    · rfl
    · simp only [map_smul, smul_apply, smul_neg, mul_one, smul_smul]
  have h := congrFun (pair_eq A hsm hpos hY hV (t₀ := 0)) t
  simp only [mul_zero, A.Y_zero, A.Yd_zero, sub_zero, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

end AmbientGeo

variable {K : ChartClass} {c : ChartAt K} (A : AmbientGeo c.G)

/-- **The family restart law**: a launch at the point `gl z λ θ s` whose ambient launch velocity is
`κ` times the velocity there runs the same geodesic, shifted by `s` and sped up by `κ`. -/
theorem gl_restart (hsm : ContDiff ℝ 2 c.G) (hpos : ∀ w a, a ≠ 0 → 0 < c.G w a a)
    {z z' : E3} {lam θ lam' θ' s κ : ℝ}
    (hz' : PolarCapScatChart3D.Ψ c.O c.rr c.d c.η z' = gl c A z lam θ s)
    (hu : uvec c z' lam' θ' = κ • gv c A z lam θ s) (t : ℝ) :
    gl c A z' lam' θ' t = gl c A z lam θ (s + κ * t) ∧
      gv c A z' lam' θ' t = κ • gv c A z lam θ (s + κ * t) := by
  unfold gl gv at *
  rw [hz', hu, (AmbientGeo.smul A hsm hpos _ _ κ t).1, (AmbientGeo.smul A hsm hpos _ _ κ t).2,
    (AmbientGeo.add A hsm hpos _ _ s (κ * t)).1, (AmbientGeo.add A hsm hpos _ _ s (κ * t)).2]
  exact ⟨rfl, rfl⟩

end MathlibExt.Analysis.Scattering.AmbientGeoUnique3D
