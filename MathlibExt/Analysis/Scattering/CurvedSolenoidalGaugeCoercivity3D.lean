/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D

/-!
# Curved Korn inequality and geodesic gauge invariance in 3D (BR-10g, rung 1)

This lifts two parts of `SolenoidalGaugeDecomposition3D` (#1559) from the Euclidean metric to a
curved one, given through its Christoffel symbols `Γ^k_{ij}`. For a 1-form `v = (v_k)` write
`(d^s_g v)_{ij} = (d^s v)_{ij} − ∑_k Γ^k_{ij} v_k` (`curvedSymGrad`); for `Γ` symmetric in `i, j`
(as Christoffel symbols are) this is the symmetric covariant derivative `½(∇_i v_j + ∇_j v_i)` in
coordinates. All norms (`|Dv|²`, `|d^s_g v|²`, `|v|²`) are Euclidean.

* `curved_korn` (**curved Korn inequality on small balls**): if `|Γ^k_{ij}| ≤ G` on the ball of
  radius `r` and `v` is `C²` with compact support in that ball, then
  `(1/4 − 108 G² r²) ∫ |Dv|² ≤ ∫ |d^s_g v|²`, so `c₀ ∫ |Dv|² ≤ ∫ |d^s_g v|²` with `c₀ > 0` as soon
  as `G r < 1/√432` (`curved_korn_pos`). The proof is #1559's Korn inequality, the pointwise
  bound `|a − b|² ≥ ½|a|² − |b|²`, `|Γ v|² ≤ 27 G² |v|²` and #1559's Poincaré inequality.
* `integral_curvedSymGrad_curve`: along a `C²` curve `γ`,
  `∫ₐᵇ ⟨d^s_g v(γ), γ' ⊗ γ'⟩ = ⟨v(γ b), γ' b⟩ − ⟨v(γ a), γ' a⟩ − ∫ₐᵇ ⟨v(γ), γ'' + Γ(γ)(γ', γ')⟩`.
* `integral_curvedSymGrad_geodesic_eq_zero` (**geodesic gauge invariance**): on a geodesic
  (`γ'' + Γ(γ)(γ', γ') = 0`) whose endpoints lie where `v` vanishes, the ray transform of
  `d^s_g v` is zero; `rayTransform_add_curvedSymGrad`: adding `d^s_g v` does not change geodesic
  ray data.
* `christoffel`: the Christoffel symbols `½ g^{kl} (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})` of a
  matrix field `g`, symmetric in `i, j` (`christoffel_symm`).

## Scope

NOT done here: the curved solenoidal-potential split `h = h^s + d^s_g u` with `u ∈ H¹₀(B_r)`
(rung 2), and a bound `|Γ| ≤ G` derived from a `C¹` metric `g`: the theorems take `Γ` as a
continuous field with that bound, which the Christoffel symbols of a `C¹` metric are on a compact
ball. Sign convention: `chrApply Γ x w = Γ(x)(w, w)` and geodesics solve `γ'' + Γ(γ)(γ', γ') = 0`; a
Christoffel map that returns the acceleration `γ''` (as in the geodesic-flow modules) is
`−chrApply`; that bridge is not built here, nor the Christoffel symbols of an explicit metric
(e.g. conformal `e^{2φ}δ`) with their bound. The constant `1/4 − 108 G² r²` is not sharp.
Mathematics classical (Sharafutdinov 1994, §3.3; Stefanov–Uhlmann–Vasy 2018, §3).
-/

@[expose] public section

open scoped InnerProductSpace ContDiff
open MeasureTheory Matrix

namespace MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D

open MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D

/-- A field of Christoffel-type symbols: `Γ x k i j = Γ^k_{ij}(x)`. -/
abbrev ChrField : Type := R3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- The Christoffel symbols `Γ^k_{ij} = ½ ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})`. -/
noncomputable def christoffel (g : R3 → M3) : ChrField := fun x k i j =>
  (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (fderiv ℝ (fun z => g z j l) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fun z => g z i l) x (EuclideanSpace.single j 1) -
      fderiv ℝ (fun z => g z i j) x (EuclideanSpace.single l 1))

/-- The Christoffel symbols of a symmetric matrix field are symmetric in the lower indices. -/
theorem christoffel_symm {g : R3 → M3} (hg : ∀ z, (g z)ᵀ = g z) (x : R3) (k i j : Fin 3) :
    christoffel g x k i j = christoffel g x k j i := by
  have hs : ∀ a b, (fun z => g z a b) = fun z => g z b a := fun a b => by
    funext z; simpa using (congrFun (congrFun (hg z) b) a)
  unfold christoffel
  rw [hs i j]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The matrix `(Γ v)_{ij} = ∑_k Γ^k_{ij} v_k`. -/
def gammaV (Γ : ChrField) (v : R3 → R3) (x : R3) : M3 :=
  Matrix.of fun i j => ∑ k, Γ x k i j * v x k

/-- The curved symmetric gradient `d^s_g v = d^s v − Γ v`. -/
noncomputable def curvedSymGrad (Γ : ChrField) (v : R3 → R3) (x : R3) : M3 :=
  symGrad v x - gammaV Γ v x

/-- The vector `Γ(x)(w, w) = (∑_{ij} Γ^k_{ij} w_i w_j)_k`. -/
def chrApply (Γ : ChrField) (x w : R3) : R3 :=
  WithLp.toLp 2 fun k => ∑ i, ∑ j, Γ x k i j * w i * w j

/-! ### Pointwise bounds -/

theorem frob_sub_self_ge (A B : M3) :
    (1 / 2) * frob A A - frob B B ≤ frob (A - B) (A - B) := by
  simp only [frob, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j - 2 * B i j)]

theorem frob_gammaV_le {Γ : ChrField} {v : R3 → R3} {x : R3} {G : ℝ}
    (hG : ∀ k i j, |Γ x k i j| ≤ G) :
    frob (gammaV Γ v x) (gammaV Γ v x) ≤ 27 * G ^ 2 * ∑ k, v x k ^ 2 := by
  have h1 : ∀ i j, (∑ k, Γ x k i j * v x k) ^ 2 ≤ 3 * G ^ 2 * ∑ k, v x k ^ 2 := by
    intro i j
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    gcongr
    calc ∑ k, Γ x k i j ^ 2 ≤ ∑ _k : Fin 3, G ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG k i j) 2
      _ = 3 * G ^ 2 := by simp
  have : frob (gammaV Γ v x) (gammaV Γ v x) = ∑ i, ∑ j, (∑ k, Γ x k i j * v x k) ^ 2 := by
    simp [frob, gammaV, sq]
  rw [this]
  calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 3 * G ^ 2 * ∑ k, v x k ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by simp; ring

theorem sum_jac_sq_le_frob (v : R3 → R3) (x : R3) :
    ∑ k, jac v x k 0 ^ 2 ≤ frob (jac v x) (jac v x) := by
  simp only [frob, ← sq]
  refine Finset.sum_le_sum fun k _ => ?_
  exact Finset.single_le_sum (f := fun j => jac v x k j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ 0)

/-! ### Integrability -/

section Integrable

variable {v : R3 → R3} {Γ : ChrField}

theorem continuous_gammaV_apply (hv : Continuous v) (hΓ : ∀ k i j, Continuous fun x => Γ x k i j)
    (i j : Fin 3) : Continuous fun x => gammaV Γ v x i j := by
  simp only [gammaV, Matrix.of_apply]
  exact continuous_finsetSum _ fun k _ => (hΓ k i j).mul
    ((PiLp.continuous_apply 2 _ k).comp hv)

theorem continuous_frob {A B : R3 → M3} (hA : ∀ i j, Continuous fun x => A x i j)
    (hB : ∀ i j, Continuous fun x => B x i j) : Continuous fun x => frob (A x) (B x) := by
  simp only [frob]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hA i j).mul (hB i j)

theorem continuous_symGrad_apply (hv : ContDiff ℝ 2 v) (i j : Fin 3) :
    Continuous fun x => symGrad v x i j := by
  simp only [symGrad, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact continuous_const.mul ((continuous_jac_apply hv (by simp) i j).add
    (continuous_jac_apply hv (by simp) j i))

theorem gammaV_eq_zero_of_notMem {x : R3} (hx : x ∉ tsupport v) : gammaV Γ v x = 0 := by
  have : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  ext i j; simp [gammaV, this]

theorem symGrad_eq_zero_of_notMem {x : R3} (hx : x ∉ tsupport v) : symGrad v x = 0 := by
  simp [symGrad, symPart, jac_eq_zero_of_notMem_tsupport hx]

/-- A function vanishing off `tsupport v` has compact support when `v` has. -/
theorem hasCompactSupport_of_vanish {f : R3 → ℝ} (hc : HasCompactSupport v)
    (h : ∀ x, x ∉ tsupport v → f x = 0) : HasCompactSupport f :=
  hc.mono' fun x hx => by_contra fun h' => hx (h x h')

theorem integrable_frob_curved (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) :
    Integrable fun x => frob (curvedSymGrad Γ v x) (curvedSymGrad Γ v x) := by
  have hcs : ∀ i j, Continuous fun x => curvedSymGrad Γ v x i j := fun i j => by
    simp only [curvedSymGrad, Matrix.sub_apply]
    exact (continuous_symGrad_apply hv i j).sub (continuous_gammaV_apply hv.continuous hΓ i j)
  refine (continuous_frob hcs hcs).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hc fun x hx => ?_)
  simp [curvedSymGrad, symGrad_eq_zero_of_notMem hx, gammaV_eq_zero_of_notMem hx, frob]

theorem integrable_frob_symGrad (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    Integrable fun x => frob (symGrad v x) (symGrad v x) :=
  (continuous_frob (continuous_symGrad_apply hv)
    (continuous_symGrad_apply hv)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hc fun x hx => by simp [symGrad_eq_zero_of_notMem hx, frob])

theorem integrable_frob_gammaV (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) :
    Integrable fun x => frob (gammaV Γ v x) (gammaV Γ v x) :=
  (continuous_frob (continuous_gammaV_apply hv.continuous hΓ)
    (continuous_gammaV_apply hv.continuous hΓ)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hc fun x hx => by simp [gammaV_eq_zero_of_notMem hx, frob])

theorem integrable_sum_sq (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    Integrable fun x => ∑ k, v x k ^ 2 := by
  refine (continuous_finsetSum _ fun k _ =>
    ((PiLp.continuous_apply 2 _ k).comp hv.continuous).pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hc fun x hx => ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]

end Integrable

/-! ### Curved Korn -/

/-- **Curved Korn inequality on a ball.** If `|Γ^k_{ij}| ≤ G` on the ball of radius `r` and `v`
is `C²` with compact support in that ball, then `(1/4 − 108 G² r²) ∫ |Dv|² ≤ ∫ |d^s_g v|²`. -/
theorem curved_korn {v : R3 → R3} {Γ : ChrField} {r G : ℝ} (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) (hr : ∀ x ∈ tsupport v, ‖x‖ ≤ r)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j)
    (hG : ∀ x, ‖x‖ ≤ r → ∀ k i j, |Γ x k i j| ≤ G) :
    (1 / 4 - 108 * G ^ 2 * r ^ 2) * ∫ x, frob (jac v x) (jac v x) ≤
      ∫ x, frob (curvedSymGrad Γ v x) (curvedSymGrad Γ v x) := by
  -- the Christoffel term: `∫ |Γ v|² ≤ 27 G² ∫ |v|²`
  have hB : ∫ x, frob (gammaV Γ v x) (gammaV Γ v x) ≤ 27 * G ^ 2 * ∫ x, ∑ k, v x k ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_frob_gammaV hv hc hΓ) ((integrable_sum_sq hv hc).const_mul _)
      fun x => ?_
    by_cases hx : x ∈ tsupport v
    · exact frob_gammaV_le (hG x (hr x hx))
    · simp [gammaV_eq_zero_of_notMem hx, frob, image_eq_zero_of_notMem_tsupport hx]
  -- Poincaré for each component: `∫ |v|² ≤ 4 r² ∫ |Dv|²`
  have hP : ∫ x, ∑ k, v x k ^ 2 ≤ 4 * r ^ 2 * ∫ x, frob (jac v x) (jac v x) := by
    have hk : ∀ k : Fin 3, ∫ x, v x k ^ 2 ≤ 4 * r ^ 2 * ∫ x, jac v x k 0 ^ 2 := by
      intro k
      have hts : tsupport (fun z => v z k) ⊆ tsupport v :=
        tsupport_comp_subset (g := fun y : R3 => y k) (by simp) v
      exact integral_sq_le_poincare (contDiff_component (hv.of_le (by norm_num)) k)
        (hasCompactSupport_component hc k) (fun x hx => hr x (hts hx))
    have hint : ∀ k : Fin 3, Integrable fun x => v x k ^ 2 := fun k =>
      (((PiLp.continuous_apply 2 _ k).comp hv.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    have hintJ : ∀ k : Fin 3, Integrable fun x => jac v x k 0 ^ 2 := fun k =>
      ((continuous_jac_apply hv (by simp) k 0).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hc fun x hx => by simp [jac_eq_zero_of_notMem_tsupport hx])
    rw [integral_finsetSum _ fun k _ => hint k]
    calc ∑ k, ∫ x, v x k ^ 2 ≤ ∑ k : Fin 3, 4 * r ^ 2 * ∫ x, jac v x k 0 ^ 2 :=
          Finset.sum_le_sum fun k _ => hk k
      _ = 4 * r ^ 2 * ∫ x, ∑ k, jac v x k 0 ^ 2 := by
          rw [integral_finsetSum _ fun k _ => hintJ k, Finset.mul_sum]
      _ ≤ 4 * r ^ 2 * ∫ x, frob (jac v x) (jac v x) := by
          exact mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum _ fun k _ => hintJ k)
              (integrable_frob_jac hv hc) fun x => sum_jac_sq_le_frob v x) (by positivity)
  have hK := korn_inequality hv hc
  have hpt : ∫ x, ((1 / 2) * frob (symGrad v x) (symGrad v x) - frob (gammaV Γ v x)
      (gammaV Γ v x)) ≤ ∫ x, frob (curvedSymGrad Γ v x) (curvedSymGrad Γ v x) :=
    integral_mono (((integrable_frob_symGrad hv hc).const_mul _).sub
      (integrable_frob_gammaV hv hc hΓ)) (integrable_frob_curved hv hc hΓ)
      fun x => frob_sub_self_ge _ _
  rw [integral_sub ((integrable_frob_symGrad hv hc).const_mul _)
    (integrable_frob_gammaV hv hc hΓ), integral_const_mul] at hpt
  have hJ0 : 0 ≤ ∫ x, frob (jac v x) (jac v x) := integral_nonneg fun x => frob_self_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 27 * G ^ 2)
  nlinarith

/-- The curved Korn constant is positive on small balls: `432 (G r)² < 1` gives
`0 < 1/4 − 108 G² r²`. -/
theorem curved_korn_pos {r G : ℝ} (h : 432 * (G * r) ^ 2 < 1) :
    0 < 1 / 4 - 108 * G ^ 2 * r ^ 2 := by
  nlinarith

/-- **Non-vacuous instance**: constant symbols `Γ ≡ ε` (continuous, `|Γ| ≤ |ε|`) give
`(1/4 − 108 ε² r²) ∫ |Dv|² ≤ ∫ |d^s_ε v|²`. -/
theorem curved_korn_const {v : R3 → R3} {r ε : ℝ} (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) (hr : ∀ x ∈ tsupport v, ‖x‖ ≤ r) :
    (1 / 4 - 108 * ε ^ 2 * r ^ 2) * ∫ x, frob (jac v x) (jac v x) ≤
      ∫ x, frob (curvedSymGrad (fun _ _ _ _ => ε) v x) (curvedSymGrad (fun _ _ _ _ => ε) v x) := by
  have h := curved_korn (Γ := fun _ _ _ _ => ε) (G := |ε|) hv hc hr
    (fun _ _ _ => continuous_const) (fun _ _ _ _ _ => le_rfl)
  rwa [sq_abs] at h

/-! ### Geodesic gauge invariance -/

theorem quadForm_sub (A B : M3) (w : R3) : quadForm (A - B) w = quadForm A w - quadForm B w := by
  simp only [quadForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `⟨Γ v(x), w ⊗ w⟩ = ⟨v(x), Γ(x)(w, w)⟩`. -/
theorem quadForm_gammaV (Γ : ChrField) (v : R3 → R3) (x w : R3) :
    quadForm (gammaV Γ v x) w = ⟪v x, chrApply Γ x w⟫_ℝ := by
  simp only [quadForm, gammaV, Matrix.of_apply, chrApply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three]
  ring

theorem continuous_chrApply {Γ : ChrField} (hΓ : ∀ k i j, Continuous fun x => Γ x k i j)
    {γ γ' : ℝ → R3} (hγ : Continuous γ) (hγ' : Continuous γ') :
    Continuous fun t => chrApply Γ (γ t) (γ' t) := by
  unfold chrApply
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((hΓ k i j).comp hγ).mul ((PiLp.continuous_apply 2 _ i).comp hγ')).mul
    ((PiLp.continuous_apply 2 _ j).comp hγ')

theorem continuous_quadForm_curvedSymGrad {v : R3 → R3} {Γ : ChrField} (hv : ContDiff ℝ 1 v)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {γ γ' : ℝ → R3} (hγc : Continuous γ)
    (hγ'c : Continuous γ') : Continuous fun t => quadForm (curvedSymGrad Γ v (γ t)) (γ' t) := by
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hsplit : (fun t => quadForm (curvedSymGrad Γ v (γ t)) (γ' t)) =
      fun t => ⟪fderiv ℝ v (γ t) (γ' t), γ' t⟫_ℝ - ⟪v (γ t), chrApply Γ (γ t) (γ' t)⟫_ℝ := by
    funext t; rw [curvedSymGrad, quadForm_sub, quadForm_gammaV, quadForm_symGrad (hvd (γ t))]
  rw [hsplit]
  exact ((((hv.continuous_fderiv one_ne_zero).comp hγc).clm_apply hγ'c).inner hγ'c).sub
    ((hv.continuous.comp hγc).inner (continuous_chrApply hΓ hγc hγ'c))

/-- **The ray integral of a curved potential tensor along a curve.** For `v` of class `C¹` and a
`C²` curve `γ`,
`∫ₐᵇ ⟨d^s_g v(γ), γ' ⊗ γ'⟩ = ⟨v(γ b), γ' b⟩ − ⟨v(γ a), γ' a⟩ − ∫ₐᵇ ⟨v(γ), γ'' + Γ(γ)(γ', γ')⟩`. -/
theorem integral_curvedSymGrad_curve {v : R3 → R3} {Γ : ChrField} (hv : ContDiff ℝ 1 v)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {γ γ' γ'' : ℝ → R3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : Continuous γ'') (a b : ℝ) :
    ∫ t in a..b, quadForm (curvedSymGrad Γ v (γ t)) (γ' t) =
      ⟪v (γ b), γ' b⟫_ℝ - ⟪v (γ a), γ' a⟫_ℝ -
        ∫ t in a..b, ⟪v (γ t), γ'' t + chrApply Γ (γ t) (γ' t)⟫_ℝ := by
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hγ'c : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
  have hc1 : Continuous fun t => quadForm (symGrad v (γ t)) (γ' t) := by
    have : (fun t => quadForm (symGrad v (γ t)) (γ' t)) =
        fun t => ⟪fderiv ℝ v (γ t) (γ' t), γ' t⟫_ℝ := by
      funext t; exact quadForm_symGrad (hvd (γ t)) (γ' t)
    rw [this]
    exact (((hv.continuous_fderiv one_ne_zero).comp hγc).clm_apply hγ'c).inner hγ'c
  have hc2 : Continuous fun t => ⟪v (γ t), chrApply Γ (γ t) (γ' t)⟫_ℝ :=
    (hv.continuous.comp hγc).inner (continuous_chrApply hΓ hγc hγ'c)
  have hc3 : Continuous fun t => ⟪v (γ t), γ'' t⟫_ℝ := (hv.continuous.comp hγc).inner hγ''
  have hsplit : (fun t => quadForm (curvedSymGrad Γ v (γ t)) (γ' t)) =
      fun t => quadForm (symGrad v (γ t)) (γ' t) - ⟪v (γ t), chrApply Γ (γ t) (γ' t)⟫_ℝ := by
    funext t; rw [curvedSymGrad, quadForm_sub, quadForm_gammaV]
  rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable a b)
    (hc2.intervalIntegrable a b), integral_symGrad_curve hv hγ hγ' hγ'' a b]
  have hadd : (fun t => ⟪v (γ t), γ'' t + chrApply Γ (γ t) (γ' t)⟫_ℝ) =
      fun t => ⟪v (γ t), γ'' t⟫_ℝ + ⟪v (γ t), chrApply Γ (γ t) (γ' t)⟫_ℝ := by
    funext t; exact inner_add_right _ _ _
  rw [hadd, intervalIntegral.integral_add (hc3.intervalIntegrable a b)
    (hc2.intervalIntegrable a b)]
  ring

/-- **Geodesic gauge invariance.** On a geodesic `γ'' + Γ(γ)(γ', γ') = 0` whose endpoints lie
where `v` vanishes, `∫ₐᵇ ⟨d^s_g v(γ), γ' ⊗ γ'⟩ = 0`. -/
theorem integral_curvedSymGrad_geodesic_eq_zero {v : R3 → R3} {Γ : ChrField}
    (hv : ContDiff ℝ 1 v) (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {γ γ' γ'' : ℝ → R3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : Continuous γ'') (hgeo : ∀ t, γ'' t + chrApply Γ (γ t) (γ' t) = 0) {a b : ℝ}
    (ha : v (γ a) = 0) (hb : v (γ b) = 0) :
    ∫ t in a..b, quadForm (curvedSymGrad Γ v (γ t)) (γ' t) = 0 := by
  rw [integral_curvedSymGrad_curve hv hΓ hγ hγ' hγ'' a b, ha, hb]
  simp [hgeo]

/-- **Chords outside the support.** For `v` with `γ a, γ b ∉ tsupport v` on a geodesic, the ray
transform of `d^s_g v` vanishes. -/
theorem integral_curvedSymGrad_geodesic_eq_zero_of_notMem {v : R3 → R3} {Γ : ChrField}
    (hv : ContDiff ℝ 1 v) (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {γ γ' γ'' : ℝ → R3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : Continuous γ'') (hgeo : ∀ t, γ'' t + chrApply Γ (γ t) (γ' t) = 0) {a b : ℝ}
    (ha : γ a ∉ tsupport v) (hb : γ b ∉ tsupport v) :
    ∫ t in a..b, quadForm (curvedSymGrad Γ v (γ t)) (γ' t) = 0 :=
  integral_curvedSymGrad_geodesic_eq_zero hv hΓ hγ hγ' hγ'' hgeo
    (image_eq_zero_of_notMem_tsupport ha) (image_eq_zero_of_notMem_tsupport hb)

/-- **Gauge invariance of geodesic ray data.** Adding `d^s_g v` to a tensor field `h` does not
change its integrals along a geodesic whose endpoints lie where `v` vanishes. -/
theorem rayTransform_add_curvedSymGrad {v : R3 → R3} {Γ : ChrField} (hv : ContDiff ℝ 1 v)
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {γ γ' γ'' : ℝ → R3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : Continuous γ'') (hgeo : ∀ t, γ'' t + chrApply Γ (γ t) (γ' t) = 0) {a b : ℝ}
    (ha : v (γ a) = 0) (hb : v (γ b) = 0) {h : R3 → M3}
    (hh : IntervalIntegrable (fun t => quadForm (h (γ t)) (γ' t)) volume a b) :
    ∫ t in a..b, quadForm (h (γ t) + curvedSymGrad Γ v (γ t)) (γ' t) =
      ∫ t in a..b, quadForm (h (γ t)) (γ' t) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hγ'c : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
  have hI := (continuous_quadForm_curvedSymGrad hv hΓ hγc hγ'c).intervalIntegrable (μ := volume) a b
  simp only [quadForm_add]
  rw [intervalIntegral.integral_add hh hI,
    integral_curvedSymGrad_geodesic_eq_zero hv hΓ hγ hγ' hγ'' hgeo ha hb, add_zero]

end MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D
