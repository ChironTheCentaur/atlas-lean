/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

/-!
# The conformal Jacobi weight is `O(√η)`-close to the flat one on thin caps (BR-12j, J1)

`ConformalOuterShellLinearPeeling3D` weights the chord transform of the unknown conformal metric
`g₂ = e^{2f} g₁` by the flow derivative `DΦ₂`. On a cap where `g₁` is Euclidean the flat flow
derivative is `flatD τ (x, v) = (x + τ v, v)`. This file proves that the two weights differ by
`O(√η)` along every chord of a cap of depth `η`, with constants that do not involve any
semiclassical parameter.

* `linear_ode_compare`: two solutions of `Y' = Bᵢ Y` with the same start, `‖B₁‖ ≤ M`,
  `‖B₂ − B₁‖ ≤ K` and `‖Y₁‖ ≤ N`, satisfy `‖Y₂ t − Y₁ t‖ ≤ K N t e^{(M+K) t}` (Grönwall).
* `flatD`: the Euclidean flow derivative, solving `Y' = G₁ Y` with `G₁ (x, v) = (v, 0)`.
* `DPhi_zero`: the flow derivative of a `ConformalChordFlow` is the identity at time `0`.
* `chord_halfLength_sq_le`: a straight chord with both ends on the sphere of radius `r` and its
  midpoint at depth at most `η` has half-length `T` with `T² ≤ 2 r η`.
* `weight_sub_flat_le` (headline): if `τ ↦ DΦ₂ p τ` solves the variational equation with a
  coefficient within `K` of `G₁`, then on chord times `τ ≤ 2T` the weight error is at most
  `Cw K r η₀ · √η` for `η ≤ η₀`.
* `chordTransform_sub_flat_le`: the same bound for the weighted chord transform of #1579.

`η` is the depth of the chord's midpoint below the sphere ON WHICH THE CHORD ENDS. The chords of
`chordTransform` in #1579 end on `S_R`, so for them `η` is the depth below `S_R`; for a cap at a
level `r_c < R` it is `R − r_c + η_cap`, not the cap depth. The `O(√η)` gain is real only for caps
next to the sphere where the chords end (for #1579, a thin collar under `S_R`), or for chords cut
at the cap's own level.

## Scope (read before using)

* The variational equation for `DΦ₂` is a HYPOTHESIS (`IsVarEqOn`): `ConformalChordFlow` carries
  the derivative `DΦ₂` but not the equation it solves. #1540's `flow_hasFDerivAt_varSol` provides it
  for `C¹` fields; that wiring is not done here.
* The bound `‖G₂ − G₁‖ ≤ K` on the coefficient is also a hypothesis. For the conformal field
  `a₂ (x, v) = ‖v‖² ∇f − 2 ⟪∇f, v⟫ v` it holds with `K = 3 C₂ V² + 6 C₁ V` when `‖∇²f‖ ≤ C₂`,
  `‖∇f‖ ≤ C₁` and the speed is at most `V` (`conformalGen_sub_le`); that this generator is the
  derivative of the field is not formalized. `V` must bound the Euclidean speed along the
  `g₂`-trajectory (about `e^{osc f}`), and `C₁`, `C₂` must bound `∇f`, `∇²f` along that trajectory,
  not only on the straight `g₁`-chord. Only `g₁` Euclidean is treated.
* Only the weight is compared. Absorbing the weight error into a flat coercivity bound needs an
  `H^{-1/2}`-type form bound (herglotz-d1/br12j/OPEN_CHECK.md, project files); `#1592`'s `H¹`-dual
  inequality cannot absorb it.

## References

No mathematical novelty is claimed.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
-/

@[expose] public section

set_option autoImplicit false

open Set Real Filter Topology
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Comparison of two linear equations -/

theorem exp_sub_one_le_mul_exp {x : ℝ} : exp x - 1 ≤ x * exp x := by
  have h := Real.add_one_le_exp (-x)
  have he : exp (-x) * exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

theorem gronwallBound_zero_le {L ε t : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    gronwallBound 0 L ε t ≤ ε * t * exp (L * t) := by
  rcases hL.eq_or_lt with rfl | hL
  · simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hL.ne', zero_mul, zero_add]
    have h := exp_sub_one_le_mul_exp (x := L * t)
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left h hε]

section Compare

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Comparison of linear equations.** Two solutions of `Y' = Bᵢ Y` on `[0, T]` with the same
initial value, `‖B₁‖ ≤ M`, `‖B₂ − B₁‖ ≤ K` and `‖Y₁‖ ≤ N` differ by at most `K N t e^{(M+K)t}`. -/
theorem linear_ode_compare {Y₁ Y₂ : ℝ → F} {B₁ B₂ : ℝ → F →L[ℝ] F} {T M K N : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (h1c : ContinuousOn Y₁ (Icc 0 T)) (h2c : ContinuousOn Y₂ (Icc 0 T))
    (h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt Y₁ (B₁ t (Y₁ t)) (Ici t) t)
    (h2 : ∀ t ∈ Ico 0 T, HasDerivWithinAt Y₂ (B₂ t (Y₂ t)) (Ici t) t)
    (h0 : Y₁ 0 = Y₂ 0) (hB₁ : ∀ t ∈ Ico 0 T, ‖B₁ t‖ ≤ M)
    (hB : ∀ t ∈ Ico 0 T, ‖B₂ t - B₁ t‖ ≤ K) (hY₁ : ∀ t ∈ Ico 0 T, ‖Y₁ t‖ ≤ N) :
    ∀ t ∈ Icc 0 T, ‖Y₂ t - Y₁ t‖ ≤ K * N * t * exp ((M + K) * t) := by
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => Y₂ t - Y₁ t)
    (f' := fun t => B₂ t (Y₂ t) - B₁ t (Y₁ t)) (δ := 0) (K := M + K) (ε := K * N)
    (h2c.sub h1c) (fun t ht => (h2 t ht).sub (h1 t ht)) (by simp [h0]) (fun t ht => by
      have hB₂ : ‖B₂ t‖ ≤ M + K := by
        calc ‖B₂ t‖ = ‖B₁ t + (B₂ t - B₁ t)‖ := by rw [add_sub_cancel]
          _ ≤ ‖B₁ t‖ + ‖B₂ t - B₁ t‖ := norm_add_le _ _
          _ ≤ M + K := add_le_add (hB₁ t ht) (hB t ht)
      have heq : B₂ t (Y₂ t) - B₁ t (Y₁ t) = B₂ t (Y₂ t - Y₁ t) + (B₂ t - B₁ t) (Y₁ t) := by
        rw [map_sub, _root_.sub_apply]; abel
      rw [heq]
      calc ‖B₂ t (Y₂ t - Y₁ t) + (B₂ t - B₁ t) (Y₁ t)‖
          ≤ ‖B₂ t‖ * ‖Y₂ t - Y₁ t‖ + ‖B₂ t - B₁ t‖ * ‖Y₁ t‖ :=
            (norm_add_le _ _).trans (add_le_add ((B₂ t).le_opNorm _) ((B₂ t - B₁ t).le_opNorm _))
        _ ≤ (M + K) * ‖Y₂ t - Y₁ t‖ + K * N :=
            add_le_add (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
              (mul_le_mul (hB t ht) (hY₁ t ht) (norm_nonneg _) hK))
  intro t ht
  refine (key t ht).trans ?_
  rw [sub_zero]
  exact gronwallBound_zero_le (add_nonneg hM hK) (mul_nonneg hK hN)

end Compare

/-! ## The flat flow derivative -/

/-- Phase space `ℝ³ × ℝ³`. -/
abbrev E6 := E3 × E3

/-- The flat generator `G₁ (x, v) = (v, 0)`: the derivative of the Euclidean geodesic field. -/
def flatGen : E6 →L[ℝ] E6 := (ContinuousLinearMap.snd ℝ E3 E3).prod 0

/-- The Euclidean flow derivative `flatD τ (x, v) = (x + τ v, v)`. -/
def flatD (τ : ℝ) : E6 →L[ℝ] E6 := ContinuousLinearMap.id ℝ E6 + τ • flatGen

theorem flatGen_apply (p : E6) : flatGen p = (p.2, 0) := rfl

theorem flatD_apply (τ : ℝ) (p : E6) : flatD τ p = (p.1 + τ • p.2, p.2) := by
  simp [flatD, flatGen_apply, Prod.ext_iff]

theorem norm_flatGen_le : ‖flatGen‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [flatGen_apply, Prod.norm_def, norm_zero, one_mul]
  simp only [norm_nonneg, max_eq_left]
  exact le_max_right _ _

theorem norm_flatD_le {τ : ℝ} (hτ : 0 ≤ τ) : ‖flatD τ‖ ≤ 1 + τ := by
  refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [norm_smul, Real.norm_of_nonneg hτ]
  exact mul_le_of_le_one_right hτ norm_flatGen_le

theorem flatGen_comp_flatD (τ : ℝ) : flatGen.comp (flatD τ) = flatGen := by
  ext p <;> simp [flatD_apply, flatGen_apply]

theorem hasDerivAt_flatD (τ : ℝ) :
    HasDerivAt flatD ((ContinuousLinearMap.compL ℝ E6 E6 E6 flatGen) (flatD τ)) τ := by
  rw [ContinuousLinearMap.compL_apply, flatGen_comp_flatD]
  have h : HasDerivAt (fun x : ℝ => ContinuousLinearMap.id ℝ E6 + x • flatGen) flatGen τ := by
    simpa using ((hasDerivAt_id τ).smul_const flatGen).const_add (ContinuousLinearMap.id ℝ E6)
  exact h

theorem flatD_zero : flatD 0 = ContinuousLinearMap.id ℝ E6 := by
  ext p <;> simp [flatD_apply]

theorem norm_compL_apply_le (f : E6 →L[ℝ] E6) :
    ‖ContinuousLinearMap.compL ℝ E6 E6 E6 f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g => by
    rw [ContinuousLinearMap.compL_apply]; exact ContinuousLinearMap.opNorm_comp_le f g

theorem compL_sub (a b : E6 →L[ℝ] E6) :
    ContinuousLinearMap.compL ℝ E6 E6 E6 a - ContinuousLinearMap.compL ℝ E6 E6 E6 b =
      ContinuousLinearMap.compL ℝ E6 E6 E6 (a - b) := by
  refine ContinuousLinearMap.ext fun g => ?_
  rw [_root_.sub_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_comp]

/-! ## The variational equation of `DΦ₂` -/

/-- **Named hypothesis.** `τ ↦ D p τ` solves `Y' = G τ ∘ Y` on `[0, T]`, continuously. -/
structure IsVarEqOn (D : ℝ → E6 →L[ℝ] E6) (G : ℝ → E6 →L[ℝ] E6) (T : ℝ) : Prop where
  cont : ContinuousOn D (Icc 0 T)
  deriv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt D ((G τ).comp (D τ)) (Ici τ) τ

/-- The flow at a fixed time is continuous from the right at time `0`, with value the start. -/
theorem tendsto_Φ₂_zero {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (q : E6) :
    Tendsto (fun τ => Φ.Φ₂ q τ) (𝓝[>] 0) (𝓝 q) := by
  have hc := Φ.cont_Φ (q, 0) ⟨mem_univ _, le_refl (0 : ℝ)⟩
  have h2 : ContinuousWithinAt (fun τ : ℝ => (q, τ)) (Ioi 0) 0 :=
    continuousWithinAt_const.prodMk continuousWithinAt_id
  have h3 := hc.comp h2 fun τ (hτ : (0:ℝ) < τ) => (⟨mem_univ _, (le_of_lt hτ : (0:ℝ) ≤ τ)⟩ :
    (q, τ) ∈ (univ : Set E6) ×ˢ Ici (0 : ℝ))
  have h4 := h3.tendsto
  simpa [Function.comp_def, Φ.init] using h4

/-- The space derivative of the flow at a positive time. -/
theorem hasFDerivAt_Φ₂_space {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {τ : ℝ} (hτ : 0 < τ) (q : E6) :
    HasFDerivAt (fun q => Φ.Φ₂ q τ) (Φ.DΦ₂ q τ) q := by
  have h := (Φ.hasFDeriv q τ hτ).comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := E6) (F := ℝ) q τ)
  have he : ((Φ.DΦ₂ q τ).comp (ContinuousLinearMap.fst ℝ E6 ℝ) +
      (ContinuousLinearMap.snd ℝ E6 ℝ).smulRight (geoField Φ.a₂ (Φ.Φ₂ q τ))).comp
        (ContinuousLinearMap.inl ℝ E6 ℝ) = Φ.DΦ₂ q τ := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp
  exact h.congr_fderiv he

/-- The package's field `D_zero` is redundant: `DΦ₂ p 0 = id` follows from the other fields as a
limit `τ → 0⁺` (the derivative is asked only at positive times): the mean value inequality at time
`τ` against the fixed map `DΦ₂ p 0`, then continuity of `Φ₂` and `DΦ₂` at time `0`. -/
theorem DPhi_zero_of_continuity {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (p : E6) :
    Φ.DΦ₂ p 0 = ContinuousLinearMap.id ℝ E6 := by
  set A := Φ.DΦ₂ p 0 with hA
  have key : ∀ u : E6, ∀ ε > 0, ‖u - A u‖ ≤ ε * ‖u‖ := by
    intro u ε hε
    have hc := Φ.cont_D (p, 0) ⟨mem_univ _, le_refl (0 : ℝ)⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc ε hε
    set s := δ / (2 * (‖u‖ + 1)) with hsdef
    have hs0 : 0 < s := by positivity
    have hsu : s * ‖u‖ < δ := by
      have h1 : s * (‖u‖ + 1) = δ / 2 := by
        rw [hsdef]; field_simp
      nlinarith [norm_nonneg u]
    have hb : ∀ τ ∈ Ioo 0 δ,
        ‖Φ.Φ₂ (p + s • u) τ - Φ.Φ₂ p τ - A (s • u)‖ ≤ ε * ‖s • u‖ := by
      intro τ hτ
      have h := (convex_segment p (p + s • u)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun q => Φ.Φ₂ q τ) (f' := fun q => Φ.DΦ₂ q τ) (φ := A) (C := ε)
        (fun q _ => (hasFDerivAt_Φ₂_space Φ hτ.1 q).hasFDerivWithinAt) (fun q hq => ?_)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      · simpa using h
      · have hq1 : ‖q - p‖ ≤ ‖s • u‖ := by
          obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ p (p + s • u)) ▸ hq
          simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (by positivity) ht.2
        have hsu' : ‖s • u‖ < δ := by
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        have hd : dist (q, τ) (p, (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
          exact max_lt (hq1.trans_lt hsu') hτ.2
        have := hδ' (show (q, τ) ∈ (univ : Set E6) ×ˢ Ici (0 : ℝ) from ⟨mem_univ _, hτ.1.le⟩) hd
        rw [dist_eq_norm] at this
        exact this.le
    have ht : Tendsto (fun τ => Φ.Φ₂ (p + s • u) τ - Φ.Φ₂ p τ - A (s • u)) (𝓝[>] 0)
        (𝓝 ((p + s • u) - p - A (s • u))) :=
      ((tendsto_Φ₂_zero Φ _).sub (tendsto_Φ₂_zero Φ p)).sub tendsto_const_nhds
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ‖Φ.Φ₂ (p + s • u) τ - Φ.Φ₂ p τ - A (s • u)‖ ≤ ε * ‖s • u‖ := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ using hb τ hτ
    have hle := le_of_tendsto ht.norm hev
    rw [add_sub_cancel_left, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs0] at hle
    nlinarith
  refine ContinuousLinearMap.ext fun u => ?_
  have h0 : ‖u - A u‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    have := key u (ε / (‖u‖ + 1)) (by positivity)
    have h1 : ε / (‖u‖ + 1) * ‖u‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
    linarith
  rw [norm_eq_zero, sub_eq_zero] at h0
  simpa using h0.symm

/-- The flow derivative of a `ConformalChordFlow` is the identity at time `0` (the field
`D_zero`; see `DPhi_zero_of_continuity` for a proof from the other fields). -/
theorem DPhi_zero {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (p : E6) :
    Φ.DΦ₂ p 0 = ContinuousLinearMap.id ℝ E6 :=
  Φ.D_zero p

/-- **Weight comparison.** If `τ ↦ D τ` solves the variational equation with a coefficient within
`K` of the flat generator and starts at the identity, then `‖D τ − flatD τ‖ ≤ K (1+T) τ e^{(1+K)τ}`
on `[0, T]`. -/
theorem varEq_sub_flatD_le {D G : ℝ → E6 →L[ℝ] E6} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hD : IsVarEqOn D G T) (h0 : D 0 = ContinuousLinearMap.id ℝ E6)
    (hG : ∀ τ ∈ Ico 0 T, ‖G τ - flatGen‖ ≤ K) :
    ∀ τ ∈ Icc 0 T, ‖D τ - flatD τ‖ ≤ K * (1 + T) * τ * exp ((1 + K) * τ) := by
  set C := ContinuousLinearMap.compL ℝ E6 E6 E6
  refine linear_ode_compare (B₁ := fun _ => C flatGen) (B₂ := fun τ => C (G τ)) (M := 1)
    zero_le_one hK (by linarith)
    (fun τ _ => (hasDerivAt_flatD τ).continuousAt.continuousWithinAt) hD.cont
    (fun τ _ => (hasDerivAt_flatD τ).hasDerivWithinAt) (fun τ hτ => hD.deriv τ hτ)
    (by rw [h0, flatD_zero]) (fun _ _ => (norm_compL_apply_le _).trans norm_flatGen_le)
    (fun τ hτ => ?_) (fun τ hτ => (norm_flatD_le hτ.1).trans (by linarith [hτ.2]))
  rw [compL_sub]
  exact (norm_compL_apply_le _).trans (hG τ hτ)


/-! ## The coefficient for a conformally flat metric -/

/-- `∂ₓ a₂ δx = ‖v‖² H δx − 2 ⟪v, H δx⟫ v` for `a₂ (x, v) = ‖v‖² ∇f − 2 ⟪∇f, v⟫ v`, with
`H = ∇²f (x)`. -/
def confAx (H : E3 →L[ℝ] E3) (v : E3) : E3 →L[ℝ] E3 :=
  (‖v‖ ^ 2) • H - (2 : ℝ) • (((innerSL ℝ v).comp H).smulRight v)

/-- `∂ᵥ a₂ δv = 2 ⟪v, δv⟫ ∇f − 2 ⟪∇f, δv⟫ v − 2 ⟪∇f, v⟫ δv`, with `G = ∇f (x)`. -/
def confAv (G v : E3) : E3 →L[ℝ] E3 :=
  (2 : ℝ) • (innerSL ℝ v).smulRight G - (2 : ℝ) • (innerSL ℝ G).smulRight v -
    (2 * ⟪G, v⟫_ℝ) • ContinuousLinearMap.id ℝ E3

/-- The generator `(δx, δv) ↦ (δv, ∂ₓa₂ δx + ∂ᵥa₂ δv)` of the variational equation of the
conformally flat geodesic field at `(x, v)`, with `G = ∇f (x)` and `H = ∇²f (x)`. -/
def conformalGen (G : E3) (H : E3 →L[ℝ] E3) (v : E3) : E6 →L[ℝ] E6 :=
  (ContinuousLinearMap.snd ℝ E3 E3).prod
    ((confAx H v).comp (ContinuousLinearMap.fst ℝ E3 E3) +
      (confAv G v).comp (ContinuousLinearMap.snd ℝ E3 E3))

theorem confAx_apply (H : E3 →L[ℝ] E3) (v x : E3) :
    confAx H v x = (‖v‖ ^ 2) • H x - (2 * ⟪v, H x⟫_ℝ) • v := by
  simp [confAx, mul_smul]

theorem confAv_apply (G v u : E3) :
    confAv G v u = (2 * ⟪v, u⟫_ℝ) • G - (2 * ⟪G, u⟫_ℝ) • v - (2 * ⟪G, v⟫_ℝ) • u := by
  simp [confAv, mul_smul]

theorem norm_confAx_le (H : E3 →L[ℝ] E3) (v : E3) : ‖confAx H v‖ ≤ 3 * ‖H‖ * ‖v‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [confAx_apply]
  have h1 : ‖(‖v‖ ^ 2) • H x‖ ≤ ‖v‖ ^ 2 * (‖H‖ * ‖x‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (H.le_opNorm x) (by positivity)
  have h2 : ‖(2 * ⟪v, H x⟫_ℝ) • v‖ ≤ 2 * (‖v‖ * (‖H‖ * ‖x‖)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (H.le_opNorm x) (norm_nonneg _))
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = 3 * ‖H‖ * ‖v‖ ^ 2 * ‖x‖ := by ring

theorem norm_confAv_le (G v : E3) : ‖confAv G v‖ ≤ 6 * ‖G‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [confAv_apply]
  have hi : ∀ a b : E3, ‖(2 * ⟪a, u⟫_ℝ) • b‖ ≤ 2 * (‖a‖ * ‖u‖) * ‖b‖ := fun a b => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    gcongr
    exact abs_real_inner_le_norm _ _
  have h3 : ‖(2 * ⟪G, v⟫_ℝ) • u‖ ≤ 2 * (‖G‖ * ‖v‖) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    gcongr
    exact abs_real_inner_le_norm _ _
  calc _ ≤ ‖(2 * ⟪v, u⟫_ℝ) • G - (2 * ⟪G, u⟫_ℝ) • v‖ + ‖(2 * ⟪G, v⟫_ℝ) • u‖ := norm_sub_le _ _
    _ ≤ ‖(2 * ⟪v, u⟫_ℝ) • G‖ + ‖(2 * ⟪G, u⟫_ℝ) • v‖ + ‖(2 * ⟪G, v⟫_ℝ) • u‖ :=
        add_le_add_left (norm_sub_le _ _) _
    _ ≤ 2 * (‖v‖ * ‖u‖) * ‖G‖ + 2 * (‖G‖ * ‖u‖) * ‖v‖ + 2 * (‖G‖ * ‖v‖) * ‖u‖ :=
        add_le_add (add_le_add (hi v G) (hi G v)) h3
    _ = 6 * ‖G‖ * ‖v‖ * ‖u‖ := by ring

/-- **The conformal coefficient is within `3 C₂ V² + 6 C₁ V` of the flat generator** when
`‖∇f‖ ≤ C₁`, `‖∇²f‖ ≤ C₂` and the speed is at most `V`. -/
theorem conformalGen_sub_le {G v : E3} {H : E3 →L[ℝ] E3} {C₁ C₂ V : ℝ} (hG : ‖G‖ ≤ C₁)
    (hH : ‖H‖ ≤ C₂) (hv : ‖v‖ ≤ V) :
    ‖conformalGen G H v - flatGen‖ ≤ 3 * C₂ * V ^ 2 + 6 * C₁ * V := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans hG
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans hH
  have hAx : ‖confAx H v‖ ≤ 3 * C₂ * V ^ 2 := (norm_confAx_le H v).trans (by gcongr)
  have hAv : ‖confAv G v‖ ≤ 6 * C₁ * V := (norm_confAv_le G v).trans (by gcongr)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have hq : (conformalGen G H v - flatGen) q = (0, confAx H v q.1 + confAv G v q.2) := by
    simp [conformalGen, flatGen_apply]
  rw [hq, Prod.norm_def, norm_zero]
  refine max_le (by positivity) ?_
  have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  calc ‖confAx H v q.1 + confAv G v q.2‖
      ≤ ‖confAx H v‖ * ‖q.1‖ + ‖confAv G v‖ * ‖q.2‖ :=
        (norm_add_le _ _).trans (add_le_add ((confAx H v).le_opNorm _) ((confAv G v).le_opNorm _))
    _ ≤ 3 * C₂ * V ^ 2 * ‖q‖ + 6 * C₁ * V * ‖q‖ := by gcongr
    _ = _ := by ring

/-! ## Chords of a thin cap are short -/

/-- A straight chord `t ↦ x₀ + t v` (`‖v‖ = 1`) with both ends `x₀ ± T v` on the sphere of radius
`r` and its midpoint at depth at most `η ≤ r` has `T² ≤ 2 r η`. -/
theorem chord_halfLength_sq_le {x₀ v : E3} {r η T : ℝ} (hv : ‖v‖ = 1)
    (hp : ‖x₀ + T • v‖ = r) (hm : ‖x₀ - T • v‖ = r) (hd : r - η ≤ ‖x₀‖) (hηr : η ≤ r) :
    T ^ 2 ≤ 2 * r * η := by
  have h1 := norm_add_sq_real x₀ (T • v)
  have h2 := norm_sub_sq_real x₀ (T • v)
  have hTv : ‖T • v‖ ^ 2 = T ^ 2 := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hp, hTv] at h1
  rw [hm, hTv] at h2
  have h3 : (r - η) ^ 2 ≤ ‖x₀‖ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
  nlinarith [sq_nonneg η]

theorem chord_halfLength_le {x₀ v : E3} {r η T : ℝ} (hv : ‖v‖ = 1) (hT : 0 ≤ T)
    (hp : ‖x₀ + T • v‖ = r) (hm : ‖x₀ - T • v‖ = r) (hd : r - η ≤ ‖x₀‖) (hηr : η ≤ r) :
    T ≤ √(2 * r * η) := by
  rw [← Real.sqrt_sq hT]
  exact Real.sqrt_le_sqrt (chord_halfLength_sq_le hv hp hm hd hηr)

/-! ## The weight error on cap chords -/

/-- The constant of the weight bound: `K (1 + 2√(2rη₀)) · 2√(2r) · e^{(1+K) 2√(2rη₀)}`. -/
def weightConst (K r η₀ : ℝ) : ℝ :=
  K * (1 + 2 * √(2 * r * η₀)) * (2 * √(2 * r)) * exp ((1 + K) * (2 * √(2 * r * η₀)))

theorem weightConst_nonneg {K r η₀ : ℝ} (hK : 0 ≤ K) : 0 ≤ weightConst K r η₀ := by
  unfold weightConst; positivity

/-- **Weight error on cap chords (headline).** Let `Φ` be a conformal chord flow and `p` a launch
point whose flow derivative `τ ↦ DΦ₂ p τ` solves the variational equation on `[0, 2T]` with a
coefficient within `K` of the flat generator. If `T² ≤ 2 r η` (`chord_halfLength_sq_le`: a
chord ending on the sphere of radius `r` whose midpoint is at depth at most `η` below THAT sphere)
and `η ≤ η₀`, then on all chord times
`‖DΦ₂ p τ − flatD τ‖ ≤ weightConst K r η₀ · √η`. The constant involves no semiclassical
parameter. -/
theorem weight_sub_flat_le {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (p : E6) {G : ℝ → E6 →L[ℝ] E6}
    {r η η₀ K T : ℝ} (hr : 0 ≤ r) (hη₀ : η ≤ η₀) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hTη : T ^ 2 ≤ 2 * r * η) (hD : IsVarEqOn (Φ.DΦ₂ p) G (2 * T))
    (hG : ∀ τ ∈ Ico 0 (2 * T), ‖G τ - flatGen‖ ≤ K) :
    ∀ τ ∈ Icc 0 (2 * T), ‖Φ.DΦ₂ p τ - flatD τ‖ ≤ weightConst K r η₀ * √η := by
  intro τ hτ
  refine (varEq_sub_flatD_le (by linarith) hK hD (DPhi_zero Φ p) hG τ hτ).trans ?_
  have hTs : T ≤ √(2 * r * η) := by rw [← Real.sqrt_sq hT]; exact Real.sqrt_le_sqrt hTη
  have hs0 : √(2 * r * η) ≤ √(2 * r * η₀) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη₀ (by linarith))
  have hsplit : √(2 * r * η) = √(2 * r) * √η := Real.sqrt_mul (by linarith) η
  have hτ1 : τ ≤ 2 * √(2 * r) * √η := by rw [mul_assoc, ← hsplit]; linarith [hτ.2]
  have hτ2 : τ ≤ 2 * √(2 * r * η₀) := by linarith [hτ.2]
  have hA : 1 + 2 * T ≤ 1 + 2 * √(2 * r * η₀) := by linarith
  have hE : exp ((1 + K) * τ) ≤ exp ((1 + K) * (2 * √(2 * r * η₀))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ2 (by linarith))
  unfold weightConst
  calc K * (1 + 2 * T) * τ * exp ((1 + K) * τ)
      ≤ K * (1 + 2 * √(2 * r * η₀)) * (2 * √(2 * r) * √η) *
          exp ((1 + K) * (2 * √(2 * r * η₀))) := by
        gcongr
        · linarith [hτ.1]
    _ = _ := by ring

/-- The flat weight, as a `DΦ`-type family. -/
def flatWeight : E6 → ℝ → E6 →L[ℝ] E6 := fun _ τ => flatD τ

/-- **The weighted chord transform of #1579 differs from the flat one by `O(√η)`.** For a chord
`γ` of half-time `T` with `T² ≤ 2 r η`, if every launch point on it satisfies the hypotheses of
`weight_sub_flat_le` and the field `P_v w` is bounded by `P` on the chord, then the two weighted
transforms differ by at most `2T · weightConst K r η₀ · √η · P`. -/
theorem chordTransform_sub_flat_le {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R : ℝ} (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (w : E3 → E3) (γ γ' : ℝ → E3)
    {r η η₀ K T P : ℝ} (hr : 0 ≤ r) (hη₀ : η ≤ η₀) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hTη : T ^ 2 ≤ 2 * r * η)
    (hD : ∀ s ∈ Icc 0 (2 * T), ∃ G : ℝ → E6 →L[ℝ] E6,
      IsVarEqOn (Φ.DΦ₂ (γ (s - T), γ' (s - T))) G (2 * T) ∧
        ∀ τ ∈ Ico 0 (2 * T), ‖G τ - flatGen‖ ≤ K)
    (hP : ∀ s ∈ Icc 0 (2 * T), ‖projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))‖ ≤ P)
    (hi₂ : IntervalIntegrable (fun s => Φ.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
      (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))) MeasureTheory.volume 0 (2 * T))
    (hi₁ : IntervalIntegrable (fun s => flatWeight (γ (s - T), γ' (s - T)) (2 * T - s)
      (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))) MeasureTheory.volume 0 (2 * T)) :
    ‖chordTransform g₁ Φ.DΦ₂ w γ γ' T - chordTransform g₁ flatWeight w γ γ' T‖ ≤
      weightConst K r η₀ * √η * P * (2 * T) := by
  unfold chordTransform
  rw [← intervalIntegral.integral_sub hi₂ hi₁]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * T)
    (C := weightConst K r η₀ * √η * P) (f := fun s =>
      Φ.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T)))) -
      flatWeight (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))) (fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      have hs' : s ∈ Icc 0 (2 * T) := ⟨hs.1.le, hs.2⟩
      obtain ⟨G, hG, hGK⟩ := hD s hs'
      have hW := weight_sub_flat_le Φ _ hr hη₀ hK hT hTη hG hGK (2 * T - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [← _root_.sub_apply]
      refine ((Φ.DΦ₂ _ _ - flatWeight _ _).le_opNorm _).trans ?_
      have hz : ‖((0 : E3), projP g₁ (γ (s - T)) (γ' (s - T)) (w (γ (s - T))))‖ ≤ P := by
        rw [Prod.norm_def, norm_zero]
        exact max_le ((norm_nonneg _).trans (hP s hs')) (hP s hs')
      exact mul_le_mul hW hz (norm_nonneg _)
        (mul_nonneg (weightConst_nonneg hK) (Real.sqrt_nonneg _)))
  rwa [sub_zero, abs_of_nonneg (by linarith)] at h

end MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
