/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
public import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-!
# The named collar hypothesis of BR-12c-2 for the frozen Euclidean weight (BR-12i R1)

`CollarGradInjectivity g₁ Dg₁ DΦ₂ r₀ R` (`ConformalOuterShellLinearPeeling3D`) asks that the linear
weighted transform

`chordTransform g₁ DΦ₂ w γ γ' T = ∫₀^{2T} DΦ₂(γ(s-T), γ'(s-T); 2T - s) (0, P_{γ'} w(γ(s-T))) ds`

vanishing on every collar chord force a gradient field `w = ∇h` to vanish on a collar. Here it is
proved for `g₁ = euclid3D` and the **frozen** weight `DΦ₂ = (euclidChordFlow r₀ R).DΦ₂`, the
derivative of the free flow `(x, v) ↦ (x + τ v, v)`.

## What this is and what it is not

This is the **flat, frozen** case only. In the rigidity argument of BR-12c-2 the weight is the
flow derivative of the UNKNOWN metric `g₂ = e^{2f} g₁`, so the Euclidean weight is the weight of
the pair `(euclid3D, euclid3D)`, i.e. of `f = 0`. The theorem below therefore does not prove
rigidity for any nonzero `f`; it shows that the named hypothesis is satisfiable, and it is the
leading term of the perturbative route (BR-12i R2-R4: Jacobi expansion of the `g₂` weight,
perturbed cap coercivity, wiring), which is not done.

## The proof

* On a Euclidean unit chord `γ(t) = p + (t + T) v`, `|v| = 1`, the frozen weight is
  `DΦ(τ)(0, u) = (τ u, u)`, and `⟪v, P_v ∇h⟫ = -⟪∇h, v⟫ = -(d/ds) h(γ)`. Integrating by parts, with
  `h = 0` at the entry point on `S_R`, gives `⟪v, fst (chordTransform)⟫ = -∫ h(γ)`
  (`inner_fst_chordTransform_euclid`).
* The chords of `ShellXRayVanishes` (#1589) are unit-speed geodesics on any `[a, b]`; a shift of the
  parameter by `(a + b) / 2` turns them into the unit chords on `[-T, T]` used here
  (`isUnitShellGeodesic_shift`). So zero data give `ShellXRayVanishes` on the shell above
  `r_c - δ`, and `shell_xray_injective_euclid` (#1589) gives `h = 0` there.
* `h` then vanishes on the open set `‖z‖ > r_c - δ`, so `∇h = 0`, so `w = 0` on the thinner collar
  of depth `δ' = δ / 2`.

## Main results

* `inner_fst_chordTransform_euclid`: the frozen weighted transform contains the scalar X-ray.
* `shellXRayVanishes_of_chordTransform_euclid`: zero collar data give `ShellXRayVanishes`.
* `collarGradInjectivity_euclid`: `CollarGradInjectivity euclid3D 0 (euclidChordFlow r₀ R).DΦ₂ r₀ R`
  for `0 ≤ r₀ < R`, with `δ = (r_c - r₀) / 2`, `δ' = δ / 2`.

## References

No mathematical novelty is claimed: injectivity of the Euclidean X-ray transform on a shell
(Helgason's support theorem) and the conformal linearization are classical; the local version is
Stefanov–Uhlmann–Vasy.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D (euclidG euclidDg)
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D (ShellXRayVanishes)
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D (shell_xray_injective_euclid)

namespace MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D

lemma euclid3D_apply (x a b : E3) : euclid3D x a b = inner ℝ a b := by
  rw [euclid3D, innerSL_apply_apply]

/-! ## Reparametrizing chords -/

/-- `t ↦ t + c` maps `[-T, T]` onto `[a, b]` when `T = (b - a) / 2`, `c = (a + b) / 2`. -/
lemma shift_mapsTo_Icc {a b : ℝ} :
    MapsTo (fun t : ℝ => t + (a + b) / 2) (Icc (-((b - a) / 2)) ((b - a) / 2)) (Icc a b) :=
  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma hasDerivWithinAt_shift_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} {a b : ℝ} (h : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t) :
    ∀ t ∈ Icc (-((b - a) / 2)) ((b - a) / 2),
      HasDerivWithinAt (fun t => γ (t + (a + b) / 2)) (γ' (t + (a + b) / 2))
        (Icc (-((b - a) / 2)) ((b - a) / 2)) t := by
  intro t ht
  have hh : HasDerivWithinAt (fun t : ℝ => t + (a + b) / 2) (1 : ℝ)
      (Icc (-((b - a) / 2)) ((b - a) / 2)) t :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id' t).add_const _)
  have := (h _ (shift_mapsTo_Icc ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hh
    shift_mapsTo_Icc
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

/-- A unit-speed Euclidean shell geodesic on `[a, b]` (the chords of #1589's
`ShellXRayVanishes`), shifted to `[-T, T]`, is a unit shell geodesic in the sense of
`CollarGradInjectivity`, on any larger shell. -/
lemma isUnitShellGeodesic_shift {ρ r₀ R a b : ℝ} (hρ : r₀ ≤ ρ) (hab : a < b)
    {γ γ' γ'' : ℝ → E3} (h : ShellGeodesicOn euclidG euclidDg γ γ' γ'' ρ R a b) :
    IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) (fun t => γ (t + (a + b) / 2))
      (fun t => γ' (t + (a + b) / 2)) (fun t => γ'' (t + (a + b) / 2)) r₀ R ((b - a) / 2) where
  hτ := by linarith
  in_shell t ht := by
    have := h.in_shell _ (shift_mapsTo_Icc ht)
    exact ⟨hρ.trans this.1, this.2⟩
  hasDeriv_γ := hasDerivWithinAt_shift_Icc h.hasDeriv_γ
  hasDeriv_γ' := hasDerivWithinAt_shift_Icc h.hasDeriv_γ'
  ode t ht w := h.ode _ (shift_mapsTo_Icc ht) w
  unit t ht := h.unit _ (shift_mapsTo_Icc ht)

/-! ## The frozen transform contains the scalar X-ray -/

/-- **The frozen weighted transform contains the X-ray.** On a Euclidean unit chord entering at a
point where `h = 0`, for `w = ∇h` on the shell, `⟪v, fst (chordTransform)⟫ = -∫ h(γ)`. -/
theorem inner_fst_chordTransform_euclid {r₀ R : ℝ} {h : E3 → ℝ} {w : E3 → E3}
    (hh : ContDiff ℝ 1 h)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, euclid3D x (w x) u = fderiv ℝ h x u)
    {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ R T)
    (h0 : h (γ (-T)) = 0) :
    inner ℝ (γ' (-T)) (chordTransform euclid3D (euclidChordFlow r₀ R).DΦ₂ w γ γ' T).1 =
      -∫ s in (0 : ℝ)..2 * T, h (γ (-T) + s • γ' (-T)) := by
  have hT := hγ.hτ
  set p := γ (-T)
  set v := γ' (-T)
  have hv : inner ℝ v v = (1 : ℝ) := by
    have := hγ.unit (-T) ⟨le_rfl, by linarith⟩
    rwa [euclid3D_apply] at this
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hD : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  -- the gradient, continuous
  let G : E3 → E3 := fun x => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ h x)
  have hG : Continuous G := (InnerProductSpace.toDual ℝ E3).symm.continuous.comp hD
  have hGi : ∀ x u, inner ℝ (G x) u = fderiv ℝ h x u := fun x u =>
    InnerProductSpace.toDual_symm_apply
  have hwG : ∀ x ∈ outerShell3D r₀ R, w x = G x := fun x hx => by
    refine ext_inner_right ℝ fun u => ?_
    rw [← euclid3D_apply, hw x hx, hGi]
  -- the integrand on `[0, 2T]`
  let P : ℝ → E3 := fun s =>
    inner ℝ v v • G (p + s • v) - (2 * inner ℝ (G (p + s • v)) v) • v
  have hPc : Continuous P := by
    have hl : Continuous fun s : ℝ => G (p + s • v) :=
      hG.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact ((continuous_const : Continuous fun _ : ℝ => (inner ℝ v v : ℝ)).smul hl).sub
      (((continuous_const : Continuous fun _ : ℝ => (2 : ℝ)).mul (hl.inner continuous_const)).smul
        continuous_const)
  let Φ : ℝ → E3 × E3 := fun s => ((2 * T - s) • P s, P s)
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) (2 * T),
      (euclidChordFlow r₀ R).DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP euclid3D (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))) = Φ s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hs' := shift_mapsTo hs
    obtain ⟨h1, h2⟩ := euclid_geodesic_affine hγ (s - T) hs'
    have hx : γ (s - T) = p + s • v := by rw [h2, sub_add_cancel]
    rw [h1, hx, hwG _ (by rw [← hx]; exact hγ.in_shell _ hs')]
    simp [euclidChordFlow, projP, Φ, P, euclid3D_apply, real_inner_comm, v]
  have hΦc : Continuous Φ :=
    ((continuous_const.sub continuous_id : Continuous fun s : ℝ => 2 * T - s).smul hPc).prodMk hPc
  rw [chordTransform, intervalIntegral.integral_congr hcongr]
  let ℓ : E3 × E3 →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E3 E3)
  have hℓ : ∀ q : E3 × E3, ℓ q = inner ℝ v q.1 := fun q => by simp [ℓ]
  have hcomm := ℓ.intervalIntegral_comp_comm (hΦc.intervalIntegrable (μ := volume) 0 (2 * T))
  rw [hℓ] at hcomm
  rw [← hcomm]
  have hΦi : ∀ s, ℓ (Φ s) = -((2 * T - s) * fderiv ℝ h (p + s • v) v) := fun s => by
    rw [hℓ]
    simp only [Φ, P, inner_smul_right, inner_sub_right, hv, real_inner_comm (G _) v, hGi]
    ring
  simp_rw [hΦi]
  rw [intervalIntegral.integral_neg, neg_inj]
  -- integrate by parts: `d/ds [(2T - s) h(p + s v)] = -h + (2T - s) Dh v`
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  have hder : ∀ s ∈ uIcc (0 : ℝ) (2 * T), HasDerivAt (fun s => (2 * T - s) * h (p + s • v))
      (-1 * h (p + s • v) + (2 * T - s) * fderiv ℝ h (p + s • v) v) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * T - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 * T)
    have h2 : HasDerivAt (fun s => h (p + s • v)) (fderiv ℝ h (p + s • v) v) s :=
      (hd _).hasFDerivAt.comp_hasDerivAt s (hl s)
    exact h1.mul h2
  have hl' : Continuous fun s : ℝ => p + s • v := continuous_const.add
    (continuous_id.smul continuous_const)
  have hA : Continuous fun s => h (p + s • v) := hh.continuous.comp hl'
  have hB : Continuous fun s : ℝ => (2 * T - s) * fderiv ℝ h (p + s • v) v :=
    (continuous_const.sub continuous_id).mul ((hD.comp hl').clm_apply continuous_const)
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((hA.const_mul (-1)).add hB).intervalIntegrable 0 (2 * T))
  rw [intervalIntegral.integral_add ((hA.const_mul _).intervalIntegrable _ _)
    (hB.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hibp
  simp only [sub_self, zero_mul, zero_smul, add_zero, sub_zero] at hibp
  rw [h0, mul_zero] at hibp
  linarith

/-! ## From collar data to the scalar X-ray of #1589 -/

/-- **Bridge to #1589.** If the frozen weighted transform of `w = ∇h` vanishes on every unit chord
of the shell `r₀ ≤ |z| ≤ R` staying above `ρ ≥ r₀`, and `h = 0` on `S_R`, then `h` has zero X-ray
on the shell `ρ ≤ |z| ≤ R` in the sense of `ShellXRayVanishes`. -/
theorem shellXRayVanishes_of_chordTransform_euclid {r₀ ρ R : ℝ} (hρ : r₀ ≤ ρ) {h : E3 → ℝ}
    {w : E3 → E3} (hh : ContDiff ℝ 1 h) (hR : ∀ z, ‖z‖ = R → h z = 0)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, euclid3D x (w x) u = fderiv ℝ h x u)
    (hdata : ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ),
      IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ R T →
      ‖γ (-T)‖ = R → ‖γ T‖ = R → (∀ t ∈ Icc (-T) T, ρ ≤ ‖γ t‖) →
      chordTransform euclid3D (euclidChordFlow r₀ R).DΦ₂ w γ γ' T = 0) :
    ShellXRayVanishes euclidG euclidDg ρ R h := by
  intro γ γ' γ'' a b hab hγ ha hb
  have hu := isUnitShellGeodesic_shift hρ hab hγ
  have e1 : -((b - a) / 2) + (a + b) / 2 = a := by ring
  have e2 : (b - a) / 2 + (a + b) / 2 = b := by ring
  have hzero := hdata _ _ _ _ hu (by simp only [e1]; exact ha) (by simp only [e2]; exact hb)
    fun t ht => (hγ.in_shell _ (shift_mapsTo_Icc ht)).1
  have key := inner_fst_chordTransform_euclid hh hw hu (by simp only [e1]; exact hR _ ha)
  rw [hzero] at key
  simp only [e1, Prod.fst_zero, inner_zero_right, zero_eq_neg] at key
  have h2T : 2 * ((b - a) / 2) = b - a := by ring
  rw [h2T] at key
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) (b - a), h (γ a + s • γ' a) = h (γ (s + a)) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hs' : s - (b - a) / 2 ∈ Icc (-((b - a) / 2)) ((b - a) / 2) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := (euclid_geodesic_affine hu _ hs').2
    simp only [e1] at this
    have e3 : s - (b - a) / 2 + (a + b) / 2 = s + a := by ring
    have e4 : s - (b - a) / 2 + (b - a) / 2 = s := by ring
    rw [e3, e4] at this
    rw [this]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_add_right
    (fun t => h (γ t)), zero_add, sub_add_cancel] at key
  exact key

/-! ## The named hypothesis, for the frozen Euclidean weight -/

/-- **`CollarGradInjectivity` for the Euclidean metric with the frozen (free-flow) weight.**
With `δ = (r_c - r₀) / 2` and `δ' = δ / 2`. This is the weight of the pair `(euclid3D, euclid3D)`,
i.e. the case `f = 0` of BR-12c-2: FLAT AND FROZEN ONLY. The collar depth `δ` is macroscopic (half
the way down to `r₀`), since the whole shell X-ray is used; this is not a local, Stefanov–Uhlmann–
Vasy-style instance with small `δ`. -/
theorem collarGradInjectivity_euclid {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) :
    CollarGradInjectivity euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ r₀ R := by
  intro r_c hr
  have hr1 := hr.1
  have hr2 := hr.2
  refine ⟨(r_c - r₀) / 2, by linarith, (r_c - r₀) / 4, ⟨by linarith, by linarith⟩, ?_⟩
  intro h w hh hvan hw hdata x hx hx1 _
  have hρ0 : 0 < r_c - (r_c - r₀) / 2 := by linarith
  have hρR : r_c - (r_c - r₀) / 2 < R := by linarith
  have hX := shellXRayVanishes_of_chordTransform_euclid (by linarith) hh
    (fun z hz => hvan z (by rw [hz]; exact hr2)) hw hdata
  have hz := shell_xray_injective_euclid hρ0 hρR hh.continuous.continuousOn hX
  have hzero : ∀ z : E3, r_c - (r_c - r₀) / 2 < ‖z‖ → h z = 0 := fun z hz' => by
    rcases le_total ‖z‖ R with h1 | h1
    · exact hz z ⟨hz'.le, h1⟩
    · exact hvan z (hr2.trans h1)
  have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have : {z : E3 | r_c - (r_c - r₀) / 2 < ‖z‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    filter_upwards [this] with z hz' using hzero z hz'
  have hfd : fderiv ℝ h x = 0 := by rw [hev.fderiv_eq]; simp
  exact metric_eq_zero_of_forall euclid_collarMetricBounds one_pos hx fun u => by
    rw [hw x hx u, hfd, zero_apply]

end MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D
