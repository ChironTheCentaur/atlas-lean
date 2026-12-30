/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-!
# Augmented frozen 2-tensor normal operator: symbol ellipticity on all of `Sym²(ℝ³)` (BR-10b)

The frozen ultraviolet (UV) normal operator on symmetric 2-tensors, after the `t`-integral
(`gaussian_t_integral` of the scalar file), has the explicit symbol quadratic form

  `Q_λ(ξ, H) = ∫_{θ ∈ (0, 2π]} ∫_s e^{-s²} √(π/λ) e^{-π² ⟨D, ξ⟩² / λ} ⟨H D, D⟩² ds dθ`,
  `D = lineDir θ s = (cos θ, sin θ, s)`,

which is `tensorSymbolForm λ ξ H` here. At high frequency the box bound below gives the part of
`H` that touches the `ξ` direction (`h₂₂, h₀₂, h₁₂` in the frame) an extra factor `ε⁴`, so that
part is paid for by the solenoidal-gauge penalty `‖H ξ‖²`, as in the augmented operator of SUV. The
headline is the augmented lower bound, for every `ξ ∈ ℝ³` and every symmetric `H`:

* `tensor_symbol_augmented_lower`:
  `c(λ) / √(λ + π² ‖ξ‖²) · ‖H‖²_F ≤ Q_λ(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
  with the explicit constant `augConst λ = min (√π / (64800 e⁷)) ((min 1 (√λ/π))³ / 2) > 0`
  (`augConst_pos`). Here `‖H‖²_F = frob H`, `‖H ξ‖² = mulVecSq H ξ`, and `(1 + ‖ξ‖²)^{3/2}` is
  written `(1 + ‖ξ‖²) * √(1 + ‖ξ‖²)`. The penalty weight has order `-3` in `ξ`, so the
  penalty term is the symbol of `d^s M δ^s` with `M` of order `-3`, an operator of order `-1`
  like the normal operator, as in Stefanov–Uhlmann–Vasy 2018, Prop. 3.3.

## Proof (elementary, constants explicit)

1. Cylindrical change of variables `u = r · D(θ, s)` with Jacobian `r²` (`lintegral_cyl`),
   turning `Q_λ` into an integral over `u ∈ ℝ³` (`lintegral_region_le`).
2. An orthonormal frame `b` with `b 0` horizontal and `ξ = ‖ξ‖ b 2` (`exists_frame`), and the
   box `w ∈ [1,2] × [-1,1] × [-ε, ε]` in that frame (`frameBox`, `box_lower`).
3. A one-variable Gram bound for `∫_{-ε}^{ε} (p + q z + r z²)²` (`gram_quad_lower`).
4. The window `ε = 1` when `π ‖ξ‖ ≤ √λ`, else `ε = √λ / (π ‖ξ‖)`; at high frequency the part of
   `H` normal to `ξ⊥` is paid for by the penalty (`penalty_key`).

## Credits

Primary source: Stefanov–Uhlmann–Vasy, *Inverting the local geodesic X-ray transform on tensors*,
J. Anal. Math. 136 (2018), arXiv:1410.5145, Prop. 3.3 (ellipticity of `N_z + d^s_z M δ^s_z` with
`M ∈ Ψ^{-3}`), with Lemma 3.4 (ellipticity on `ker σ(δ^s)`, the `T` part here) and Lemma 3.5.
The same construction is re-used in Stefanov–Uhlmann–Vasy, *Local and global boundary rigidity
and the geodesic X-ray transform in the normal gauge*, Ann. of Math. 194 (2021),
arXiv:1702.03638. Scalar case: Uhlmann–Vasy, Invent. Math. 205 (2016), arXiv:1210.2084. The
mathematics is known; this file is its formalization in the frozen model, with our own
elementary route and constants.

## Scope

* Frozen model only, fixed `λ > 0`; the constant degrades like `λ^{3/2}` as `λ → 0`.
* SUV need the parameter `z` large for 2-tensors because, in the curved problem, lower-order
  terms of the true operator must be absorbed at finite points. The frozen model has no such
  terms: its form is exactly `Q_λ`, so the bound here holds for every `λ > 0`.
* `tensorSymbolForm` is the explicit quadratic form above. Identifying it with the symbol of
  the operator `N^{(2)}_λ` (the 6×6 symbol, BR-10a) is NOT done here.
* The operator (Plancherel) form on Schwartz tensor fields is NOT done here; it is wiring once
  the BR-10a symbol identity lands.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D

open MeasureTheory Real intervalIntegral
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-! ## Part 1: Gaussian-free Gram bounds in one variable -/

theorem integral_sq_quad (ε p q r : ℝ) :
    ∫ z in (-ε)..ε, (p + q * z + r * z ^ 2) ^ 2 =
      2 * ε * p ^ 2 + 2 / 3 * ε ^ 3 * (2 * p * r + q ^ 2) + 2 / 5 * ε ^ 5 * r ^ 2 := by
  have h : ∀ z : ℝ, (p + q * z + r * z ^ 2) ^ 2 = p ^ 2 + (2 * p * q) * z ^ 1 +
      (q ^ 2 + 2 * p * r) * z ^ 2 + (2 * q * r) * z ^ 3 + r ^ 2 * z ^ 4 := fun z => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

theorem gram_quad_lower {ε : ℝ} (hε : 0 < ε) (p q r : ℝ) :
    2 * ε * (1 / 20 * (p ^ 2 + ε ^ 4 * r ^ 2) + ε ^ 2 * q ^ 2 / 3) ≤
      2 * ε * p ^ 2 + 2 / 3 * ε ^ 3 * (2 * p * r + q ^ 2) + 2 / 5 * ε ^ 5 * r ^ 2 := by
  have key : 0 ≤ 19 / 20 * p ^ 2 + 2 / 3 * p * (ε ^ 2 * r) + 3 / 20 * (ε ^ 2 * r) ^ 2 := by
    nlinarith [sq_nonneg (p + 20 / 57 * (ε ^ 2 * r)), sq_nonneg (ε ^ 2 * r)]
  have : 0 ≤ 2 * ε * (19 / 20 * p ^ 2 + 2 / 3 * p * (ε ^ 2 * r) + 3 / 20 * (ε ^ 2 * r) ^ 2) :=
    mul_nonneg (by positivity) key
  nlinarith [this]

/-! ## Part 2: coordinates, the cylindrical change of variables, periodicity -/

/-- The coordinate map `ℝ × (ℝ × ℝ) → E3`. -/
def ofTriple (p : ℝ × ℝ × ℝ) : E3 := !₂[p.1, p.2.1, p.2.2]

theorem measurePreserving_ofTriple : MeasurePreserving ofTriple := by
  set e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow) with he
  have hp : MeasurePreserving e := by
    refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0) ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have hfun : ofTriple = (WithLp.toLp 2) ∘ e.symm := by
    funext p
    ext i
    fin_cases i <;> simp [ofTriple, e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
      MeasurableEquiv.finTwoArrow, Equiv.prodCongr]
  rw [hfun]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp hp.symm

theorem lintegral_E3 (Ψ : E3 → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ u, Ψ u = ∫⁻ x, ∫⁻ y, ∫⁻ z, Ψ !₂[x, y, z] := by
  have hm := measurePreserving_ofTriple.measurable
  rw [← measurePreserving_ofTriple.lintegral_comp hΨ, Measure.volume_eq_prod,
    lintegral_prod (fun p => Ψ (ofTriple p)) (hΨ.comp hm).aemeasurable]
  congr 1; funext x
  rw [Measure.volume_eq_prod, lintegral_prod (fun q => Ψ (ofTriple (x, q)))
    (hΨ.comp (hm.comp measurable_prodMk_left)).aemeasurable]
  rfl

theorem lintegral_mul_left_subst {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z = ENNReal.ofReal r * ∫⁻ s, f (r * s) := by
  have hmap := Real.map_volume_mul_left hr.ne'
  have h1 : ∫⁻ s, f (r * s) = ENNReal.ofReal |r⁻¹| * ∫⁻ z, f z := by
    rw [← lintegral_map hf (measurable_const_mul r), hmap, lintegral_smul_measure]; rfl
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, abs_of_pos (inv_pos.2 hr),
    mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul]

theorem smul_lineDir (r θ s : ℝ) : r • lineDir θ s = !₂[r * Real.cos θ, r * Real.sin θ, r * s] := by
  ext i; fin_cases i <;> simp [lineDir]

/-- **Cylindrical change of variables** `u = r (cos θ, sin θ, s)`, Jacobian `r²`. -/
theorem lintegral_cyl (Ψ : E3 → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ u, Ψ u = ∫⁻ p in polarCoord.target, ∫⁻ s,
      ENNReal.ofReal (p.1 ^ 2) * Ψ (p.1 • lineDir p.2 s) := by
  have hmeas : Measurable fun q : (ℝ × ℝ) × ℝ => Ψ !₂[q.1.1, q.1.2, q.2] := by
    refine hΨ.comp ?_
    exact (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  rw [lintegral_E3 Ψ hΨ]
  have h2 : ∫⁻ x, ∫⁻ y, ∫⁻ z, Ψ !₂[x, y, z] = ∫⁻ q : ℝ × ℝ, ∫⁻ z, Ψ !₂[q.1, q.2, z] := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas.lintegral_prod_right').aemeasurable]
  rw [h2, ← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  have hr : 0 < p.1 := hp.1
  rw [polarCoord_symm_apply, smul_eq_mul]
  have hf : Measurable fun z : ℝ => Ψ !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] :=
    hΨ.comp ((PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop))
  rw [lintegral_mul_left_subst hr _ hf, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← pow_two,
    ← lintegral_const_mul (ENNReal.ofReal (p.1 ^ 2))
      (show Measurable fun s : ℝ => Ψ !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, p.1 * s] from
        hf.comp (measurable_const_mul _))]
  simp_rw [smul_lineDir]

theorem setLIntegral_Ioo_le_Ioc_of_periodic (G : ℝ → ℝ≥0∞) (hG : Measurable G)
    (hper : ∀ θ, G (θ + 2 * π) = G θ) :
    ∫⁻ θ in Set.Ioo (-π) π, G θ ≤ ∫⁻ θ in Set.Ioc 0 (2 * π), G θ := by
  have hsub : Set.Ioo (-π) π ⊆ Set.Ioc (-π) 0 ∪ Set.Ioc 0 π := by
    intro θ hθ
    rcases le_or_gt θ 0 with h | h
    · exact Or.inl ⟨hθ.1, h⟩
    · exact Or.inr ⟨h, hθ.2.le⟩
  have hshift : ∫⁻ θ in Set.Ioc (-π) 0, G θ = ∫⁻ θ in Set.Ioc π (2 * π), G θ := by
    have hmp : MeasurePreserving (fun θ : ℝ => θ + 2 * π) := measurePreserving_add_right volume _
    have hpre : (fun θ : ℝ => θ + 2 * π) ⁻¹' Set.Ioc π (2 * π) = Set.Ioc (-π) 0 := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;>
        constructor <;> linarith [h.1, h.2]
    have h1 := hmp.setLIntegral_comp_preimage (measurableSet_Ioc (a := π) (b := 2 * π)) hG
    rw [hpre] at h1
    rw [← h1]
    exact (setLIntegral_congr_fun measurableSet_Ioc fun θ _ => hper θ).symm
  have hunion : Set.Ioc 0 (2 * π) = Set.Ioc 0 π ∪ Set.Ioc π (2 * π) :=
    (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  calc ∫⁻ θ in Set.Ioo (-π) π, G θ ≤ ∫⁻ θ in Set.Ioc (-π) 0 ∪ Set.Ioc 0 π, G θ :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ θ in Set.Ioc (-π) 0, G θ) + ∫⁻ θ in Set.Ioc 0 π, G θ := lintegral_union_le _ _ _
    _ = ∫⁻ θ in Set.Ioc 0 (2 * π), G θ := by
        rw [hshift, hunion, lintegral_union measurableSet_Ioc
          (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]

/-! ## Part 3: the bilinear form of a matrix in an orthonormal frame -/

/-- The bilinear form `(u, v) ↦ ∑ᵢⱼ Hᵢⱼ uᵢ vⱼ` of a `3 × 3` matrix. -/
def bil (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) : ℝ := ∑ i, ∑ j, H i j * u i * v j

/-- Squared Frobenius norm `‖H‖²_F = ∑ᵢⱼ Hᵢⱼ²`. -/
def frob (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, H i j ^ 2

/-- `‖H ξ‖² = ∑ᵢ (∑ⱼ Hᵢⱼ ξⱼ)²`. -/
def mulVecSq (H : Matrix (Fin 3) (Fin 3) ℝ) (ξ : E3) : ℝ := ∑ i, (∑ j, H i j * ξ j) ^ 2

theorem inner_E3 (u v : E3) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem parseval (b : OrthonormalBasis (Fin 3) ℝ E3) (w : E3) :
    ∑ a, inner ℝ (b a) w ^ 2 = ∑ i, w i ^ 2 := by
  have h := b.repr.norm_map w
  have h2 : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [h]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at h2
  simpa [b.repr_apply_apply, sq_abs] using h2

theorem bil_eq_inner (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    bil H u v = inner ℝ v (WithLp.toLp 2 fun j => ∑ i, H i j * u i : E3) := by
  rw [inner_E3, bil, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bil_eq_inner_right (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    bil H u v = inner ℝ u (WithLp.toLp 2 fun i => ∑ j, H i j * v j : E3) := by
  rw [inner_E3, bil]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem frob_eq_frame (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    frob H = ∑ a, ∑ c, bil H (b a) (b c) ^ 2 := by
  have h1 : ∀ a, ∑ c, bil H (b a) (b c) ^ 2 = ∑ j, (∑ i, H i j * b a i) ^ 2 := by
    intro a
    simp_rw [bil_eq_inner H (b a)]
    rw [parseval b]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j, ∑ a, (∑ i, H i j * b a i) ^ 2 = ∑ i, H i j ^ 2 := by
    intro j
    have := parseval b (WithLp.toLp 2 fun i => H i j : E3)
    simp only [inner_E3] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h2]
  rw [frob, Finset.sum_comm]

theorem mulVecSq_eq_frame (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (v : E3) : mulVecSq H v = ∑ a, bil H (b a) v ^ 2 := by
  simp_rw [bil_eq_inner_right H _ v]
  rw [parseval b]
  simp [mulVecSq]

theorem bil_eq_lin (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    bil H u v = inner ℝ u (Matrix.toEuclideanLin H v) := by
  rw [bil_eq_inner_right]
  congr 1

theorem bil_smul (H : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (u : E3) :
    bil H (r • u) (r • u) = r ^ 2 * bil H u u := by
  simp only [bil_eq_lin, map_smul, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

theorem bil_symm {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) (u v : E3) :
    bil H u v = bil H v u := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show H j i = H i j from by simpa using congrFun (congrFun hH i) j]
  ring

theorem bil_frame (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (w : E3) :
    bil H (b.repr.symm w) (b.repr.symm w) = ∑ a, ∑ c, w a * w c * bil H (b a) (b c) := by
  rw [← b.sum_repr_symm w, bil_eq_lin, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, bil_eq_lin]
  simp; ring

theorem bil_frame3 {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (w : E3) :
    bil H (b.repr.symm w) (b.repr.symm w) =
      (bil H (b 0) (b 0) * w 0 ^ 2 + 2 * bil H (b 0) (b 1) * (w 0 * w 1) +
        bil H (b 1) (b 1) * w 1 ^ 2) + (2 * bil H (b 0) (b 2) * w 0 + 2 * bil H (b 1) (b 2) * w 1) *
          w 2 + bil H (b 2) (b 2) * w 2 ^ 2 := by
  rw [bil_frame]
  simp only [Fin.sum_univ_three]
  rw [bil_symm hH (b 1) (b 0), bil_symm hH (b 2) (b 0), bil_symm hH (b 2) (b 1)]
  ring

theorem frob_frame3 {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    frob H = (bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
      (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2) := by
  rw [frob_eq_frame H b]
  simp only [Fin.sum_univ_three]
  rw [bil_symm hH (b 1) (b 0), bil_symm hH (b 2) (b 0), bil_symm hH (b 2) (b 1)]
  ring

theorem repr_frame_sq (b : OrthonormalBasis (Fin 3) ℝ E3) (w : E3) :
    ∑ i, (b.repr.symm w) i ^ 2 = ∑ a, w a ^ 2 := by
  rw [← parseval b]
  congr 1; funext a
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

theorem horiz_ge {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 2 = 0) (w : E3) :
    w 0 ^ 2 ≤ (b.repr.symm w) 0 ^ 2 + (b.repr.symm w) 1 ^ 2 := by
  set u := b.repr.symm w
  have hw0 : w 0 = inner ℝ (b 0) u := by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hn : ∑ i, b 0 i ^ 2 = 1 := by
    have := (b.orthonormal.1 0)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [sq_abs] using this
  rw [hw0, inner_E3]
  simp only [Fin.sum_univ_three, hb] at hn ⊢
  nlinarith [sq_nonneg (b 0 0 * u 1 - b 0 1 * u 0)]

theorem norm_eq_one_iff_E3 (u : E3) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [sq_abs]

theorem exists_horiz (n : E3) : ∃ e : E3, e 2 = 0 ∧ ‖e‖ = 1 ∧ inner ℝ e n = 0 := by
  by_cases h : n 0 ^ 2 + n 1 ^ 2 = 0
  · have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨!₂[0, 1, 0], by simp, ?_, ?_⟩
    · rw [norm_eq_one_iff_E3]; simp
    · have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      rw [inner_E3]; simp [Fin.sum_univ_three, h1]
  · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set ρ := √(n 0 ^ 2 + n 1 ^ 2) with hρ
    have hρpos : 0 < ρ := Real.sqrt_pos.2 hpos
    have hρsq : ρ ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨!₂[-n 1 / ρ, n 0 / ρ, 0], by simp, ?_, ?_⟩
    · rw [norm_eq_one_iff_E3]; simp
      field_simp; linarith
    · rw [inner_E3]; simp [Fin.sum_univ_three]; ring

theorem exists_frame (ξ : E3) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 2 = 0 ∧ ξ = ‖ξ‖ • b 2 := by
  obtain ⟨n, hn, hξ⟩ : ∃ n : E3, ‖n‖ = 1 ∧ ξ = ‖ξ‖ • n := by
    by_cases h0 : ξ = 0
    · exact ⟨!₂[0, 0, 1], by rw [norm_eq_one_iff_E3]; simp, by simp [h0]⟩
    · refine ⟨‖ξ‖⁻¹ • ξ, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  obtain ⟨e, he2, he, hen⟩ := exists_horiz n
  set v : Fin 3 → E3 := ![e, e, n] with hv
  have hon : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, v, he, hn, hen, real_inner_comm e n]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E3 = Fintype.card (Fin 3))
  have hb0 : b 0 = e := by simpa [v] using hb 0 (by simp)
  have hb2 : b 2 = n := by simpa [v] using hb 2 (by simp)
  exact ⟨b, by rw [hb0, he2], by rw [hb2]; exact hξ⟩

/-! ## Part 4: the 2-tensor symbol quadratic form -/

/-- The coordinate `i` of the line direction is continuous in `(θ, s)`. -/
theorem continuous_lineDir_apply (i : Fin 3) :
    Continuous fun q : ℝ × ℝ => (lineDir q.1 q.2) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_lineDir

theorem continuous_bil (H : Matrix (Fin 3) (Fin 3) ℝ) : Continuous fun u : E3 => bil H u u := by
  have hc : ∀ i : Fin 3, Continuous fun u : E3 => u i := fun i => PiLp.continuous_apply 2 _ i
  unfold bil
  fun_prop

/-- Integrand of the quadratic form of the frozen 2-tensor symbol, after the `t`-integral
(`gaussian_t_integral`): `e^{-s²} √(π/λ) e^{-π² ⟨D, ξ⟩² / λ} ⟨H D, D⟩²` with
`D = lineDir θ s = (cos θ, sin θ, s)`. -/
def tensorIntegrand (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-q.2 ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam)) *
    bil H (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2

/-- The angle-slope measure: `θ ∈ (0, 2π]`, `s ∈ ℝ` (the `(θ, s)` part of `paramMeasure`). -/
def angleMeasure : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume

/-- **The quadratic form `⟨σ₂(ξ) H, H⟩` of the frozen 2-tensor symbol**, as the explicit
nonnegative integral over the line family. -/
def tensorSymbolForm (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ q, tensorIntegrand lam ξ H q ∂angleMeasure

theorem tensorIntegrand_nonneg (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) :
    0 ≤ tensorIntegrand lam ξ H q := by
  unfold tensorIntegrand; positivity

theorem continuous_tensorIntegrand (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (tensorIntegrand lam ξ H) := by
  unfold tensorIntegrand
  have h1 : Continuous fun q : ℝ × ℝ => inner ℝ (lineDir q.1 q.2) ξ :=
    continuous_lineDir.inner continuous_const
  have h2 : Continuous fun q : ℝ × ℝ => bil H (lineDir q.1 q.2) (lineDir q.1 q.2) :=
    (continuous_bil H).comp continuous_lineDir
  fun_prop

theorem lineDir_sq_le (θ s : ℝ) (i : Fin 3) : (lineDir θ s) i ^ 2 ≤ 1 + s ^ 2 := by
  fin_cases i <;> simp [lineDir]
  · nlinarith [Real.cos_sq_le_one θ, sq_nonneg s]
  · nlinarith [Real.sin_sq_le_one θ, sq_nonneg s]

theorem abs_bil_lineDir_le (H : Matrix (Fin 3) (Fin 3) ℝ) (θ s : ℝ) :
    |bil H (lineDir θ s) (lineDir θ s)| ≤ (∑ i, ∑ j, |H i j|) * (1 + s ^ 2) := by
  unfold bil
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi := lineDir_sq_le θ s i
  have hj := lineDir_sq_le θ s j
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((lineDir θ s) i - (lineDir θ s) j),
    sq_nonneg ((lineDir θ s) i + (lineDir θ s) j)]

theorem one_add_sq_sq_le (s : ℝ) : (1 + s ^ 2) ^ 2 * Real.exp (-s ^ 2) ≤
    16 * Real.exp (-(1 / 2) * s ^ 2) := by
  have h1 : 1 + s ^ 2 / 4 ≤ Real.exp (s ^ 2 / 4) := by
    have := Real.add_one_le_exp (s ^ 2 / 4); linarith
  have h2 : (1 + s ^ 2) ^ 2 ≤ 16 * Real.exp (s ^ 2 / 2) := by
    have h3 : (1 + s ^ 2) ^ 2 ≤ 16 * (1 + s ^ 2 / 4) ^ 2 := by nlinarith [sq_nonneg s]
    have h4 : (1 + s ^ 2 / 4) ^ 2 ≤ Real.exp (s ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at h4
    have h5 : ((2 : ℕ) : ℝ) * (s ^ 2 / 4) = s ^ 2 / 2 := by push_cast; ring
    rw [h5] at h4
    linarith
  calc (1 + s ^ 2) ^ 2 * Real.exp (-s ^ 2) ≤ 16 * Real.exp (s ^ 2 / 2) * Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 16 * Real.exp (-(1 / 2) * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem integrable_tensorIntegrand {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Integrable (tensorIntegrand lam ξ H) angleMeasure := by
  set K : ℝ := ∑ i, ∑ j, |H i j| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 : Integrable (fun _ : ℝ => (16 * √(π / lam) * K ^ 2 : ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) := integrable_const _
  have h2 : Integrable fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (h1.mul_prod h2).mono' (continuous_tensorIntegrand lam ξ H).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tensorIntegrand_nonneg lam ξ H q)]
  have hb := abs_bil_lineDir_le H q.1 q.2
  have hbsq : bil H (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2 ≤ K ^ 2 * (1 + q.2 ^ 2) ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hexp : Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam := by positivity
    rw [neg_mul, neg_div]; linarith
  have hs := one_add_sq_sq_le q.2
  unfold tensorIntegrand
  calc Real.exp (-q.2 ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 /
        lam)) * bil H (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2
      ≤ Real.exp (-q.2 ^ 2) * (√(π / lam) * 1) * (K ^ 2 * (1 + q.2 ^ 2) ^ 2) := by
        gcongr
    _ = √(π / lam) * K ^ 2 * ((1 + q.2 ^ 2) ^ 2 * Real.exp (-q.2 ^ 2)) := by ring
    _ ≤ √(π / lam) * K ^ 2 * (16 * Real.exp (-(1 / 2) * q.2 ^ 2)) := by gcongr
    _ = 16 * √(π / lam) * K ^ 2 * Real.exp (-(1 / 2) * q.2 ^ 2) := by ring

theorem ofReal_tensorSymbolForm {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ENNReal.ofReal (tensorSymbolForm lam ξ H) =
      ∫⁻ θ in Set.Ioc 0 (2 * π), ∫⁻ s, ENNReal.ofReal (tensorIntegrand lam ξ H (θ, s)) := by
  unfold tensorSymbolForm
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_tensorIntegrand hlam ξ H)
    (Filter.Eventually.of_forall (tensorIntegrand_nonneg lam ξ H)), angleMeasure,
    lintegral_prod _ ((continuous_tensorIntegrand lam ξ H).measurable.ennreal_ofReal.aemeasurable)]

/-! ## Part 5: a region of `ℝ³` seen by the line family -/

/-- The weight of a point `u` of `ℝ³` in the box integral. -/
def boxWeight (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (u : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π ^ 2 * inner ℝ u ξ ^ 2 / lam) * bil H u u ^ 2)

theorem measurable_boxWeight (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (boxWeight lam ξ H) := by
  unfold boxWeight
  have h1 : Continuous fun u : E3 => inner ℝ u ξ := continuous_id.inner continuous_const
  have h2 := continuous_bil H
  exact (by fun_prop : Continuous fun u : E3 =>
    Real.exp (-π ^ 2 * inner ℝ u ξ ^ 2 / lam) * bil H u u ^ 2).measurable.ennreal_ofReal

theorem lineDir_periodic (θ s : ℝ) : lineDir (θ + 2 * π) s = lineDir θ s := by
  simp [lineDir]

/-- Pointwise comparison on the cylinder: a point `u = r D(θ, s)` of a region with
`1 ≤ u₀² + u₁²` and `‖u‖² ≤ 6` has box weight at most `216 e⁶ / √(π/λ)` times the line integrand. -/
theorem boxWeight_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    {r θ s : ℝ} (hr : 0 < r) (h1 : 1 ≤ (r • lineDir θ s) 0 ^ 2 + (r • lineDir θ s) 1 ^ 2)
    (h6 : (r • lineDir θ s) 0 ^ 2 + (r • lineDir θ s) 1 ^ 2 + (r • lineDir θ s) 2 ^ 2 ≤ 6) :
    ENNReal.ofReal (r ^ 2) * boxWeight lam ξ H (r • lineDir θ s) ≤
      ENNReal.ofReal (216 * Real.exp 6 / √(π / lam)) *
        ENNReal.ofReal (tensorIntegrand lam ξ H (θ, s)) := by
  have hr2 : (r • lineDir θ s) 0 ^ 2 + (r • lineDir θ s) 1 ^ 2 = r ^ 2 := by
    simp [lineDir, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
  have hz : (r • lineDir θ s) 2 = r * s := by simp [lineDir]
  rw [hr2] at h1 h6
  rw [hz] at h6
  have hr6 : r ^ 2 ≤ 6 := by nlinarith [sq_nonneg (r * s)]
  have hs6 : s ^ 2 ≤ 6 := by nlinarith [sq_nonneg s]
  have hsq : 0 < √(π / lam) := Real.sqrt_pos.2 (by positivity)
  unfold boxWeight tensorIntegrand
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inner_smul_left, bil_smul]
  simp only [RCLike.conj_to_real]
  set X := inner ℝ (lineDir θ s) ξ
  set Bv := bil H (lineDir θ s) (lineDir θ s)
  have hE : Real.exp (-π ^ 2 * (r * X) ^ 2 / lam) ≤ Real.exp (-π ^ 2 * X ^ 2 / lam) := by
    rw [Real.exp_le_exp, mul_pow]
    have : π ^ 2 * X ^ 2 / lam ≤ π ^ 2 * (r ^ 2 * X ^ 2) / lam := by
      gcongr; nlinarith [sq_nonneg X]
    rw [neg_mul, neg_mul, neg_div, neg_div]; linarith
  have hS : 1 ≤ Real.exp 6 * Real.exp (-s ^ 2) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hr3 : r ^ 2 * (r ^ 2) ^ 2 ≤ 216 := by
    have := pow_le_pow_left₀ (by positivity) hr6 3; nlinarith
  calc r ^ 2 * (Real.exp (-π ^ 2 * (r * X) ^ 2 / lam) * (r ^ 2 * Bv) ^ 2)
      = (r ^ 2 * (r ^ 2) ^ 2) * Real.exp (-π ^ 2 * (r * X) ^ 2 / lam) * Bv ^ 2 := by ring
    _ ≤ 216 * Real.exp (-π ^ 2 * X ^ 2 / lam) * Bv ^ 2 := by gcongr
    _ ≤ 216 * (Real.exp 6 * Real.exp (-s ^ 2)) * Real.exp (-π ^ 2 * X ^ 2 / lam) * Bv ^ 2 := by
        have : 0 ≤ Real.exp (-π ^ 2 * X ^ 2 / lam) * Bv ^ 2 := by positivity
        nlinarith
    _ = 216 * Real.exp 6 / √(π / lam) *
          (Real.exp (-s ^ 2) * (√(π / lam) * Real.exp (-π ^ 2 * X ^ 2 / lam)) * Bv ^ 2) := by
        field_simp

/-- **Upper bound of a box integral by the symbol form.** For any measurable region `S` with
`1 ≤ u₀² + u₁²` and `‖u‖² ≤ 6` on `S`,
`∫_S e^{-π²⟨u,ξ⟩²/λ} ⟨H u, u⟩² du ≤ (648 e⁶ / √(π/λ)) ⟨σ₂(ξ) H, H⟩`. -/
theorem lintegral_region_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (S : Set E3) (hS : MeasurableSet S)
    (hSr : ∀ u ∈ S, 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 6) :
    ∫⁻ u, S.indicator (boxWeight lam ξ H) u ≤
      ENNReal.ofReal (648 * Real.exp 6 / √(π / lam)) *
        ENNReal.ofReal (tensorSymbolForm lam ξ H) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (216 * Real.exp 6 / √(π / lam)) with hC
  set G : ℝ → ℝ≥0∞ := fun θ => ∫⁻ s, ENNReal.ofReal (tensorIntegrand lam ξ H (θ, s)) with hG
  have hmI : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (tensorIntegrand lam ξ H q) :=
    (continuous_tensorIntegrand lam ξ H).measurable.ennreal_ofReal
  have hGm : Measurable G := hmI.lintegral_prod_right'
  rw [lintegral_cyl _ ((measurable_boxWeight lam ξ H).indicator hS)]
  have hpt : ∀ p ∈ polarCoord.target, ∫⁻ s, ENNReal.ofReal (p.1 ^ 2) *
      S.indicator (boxWeight lam ξ H) (p.1 • lineDir p.2 s) ≤
        (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) p.1 * G p.2 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [hG]
    rw [← lintegral_const_mul _ (show Measurable fun s =>
      ENNReal.ofReal (tensorIntegrand lam ξ H (p.2, s)) from hmI.comp measurable_prodMk_left)]
    refine lintegral_mono fun s => ?_
    by_cases hu : p.1 • lineDir p.2 s ∈ S
    · obtain ⟨h1, h6⟩ := hSr _ hu
      have hb := boxWeight_le hlam ξ H hr h1 h6
      have hr3 : p.1 ≤ 3 := by
        have hr2 : (p.1 • lineDir p.2 s) 0 ^ 2 + (p.1 • lineDir p.2 s) 1 ^ 2 = p.1 ^ 2 := by
          simp [lineDir, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
        nlinarith [sq_nonneg ((p.1 • lineDir p.2 s) 2)]
      rw [Set.indicator_of_mem hu,
        Set.indicator_of_mem (show p.1 ∈ Set.Ioc (0 : ℝ) 3 from ⟨hr, hr3⟩)]
      exact hb
    · rw [Set.indicator_of_notMem hu, mul_zero]; exact zero_le
  calc ∫⁻ p in polarCoord.target, ∫⁻ s, ENNReal.ofReal (p.1 ^ 2) *
        S.indicator (boxWeight lam ξ H) (p.1 • lineDir p.2 s)
      ≤ ∫⁻ p in polarCoord.target, (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) p.1 * G p.2 :=
        setLIntegral_mono' polarCoord.open_target.measurableSet hpt
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) r) *
          ∫⁻ θ in Set.Ioo (-π) π, G θ := by
        have ht : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
        rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul
          ((measurable_const.indicator measurableSet_Ioc).aemeasurable) hGm.aemeasurable]
    _ ≤ (C * ENNReal.ofReal 3) * ∫⁻ θ in Set.Ioc 0 (2 * π), G θ := by
        refine mul_le_mul' ?_ ?_
        · rw [lintegral_indicator_const measurableSet_Ioc]
          gcongr
          refine (Measure.restrict_apply_le _ _).trans ?_
          simp
        · exact setLIntegral_Ioo_le_Ioc_of_periodic G hGm fun θ => by
            simp only [hG, tensorIntegrand, lineDir_periodic]
    _ = ENNReal.ofReal (648 * Real.exp 6 / √(π / lam)) *
          ENNReal.ofReal (tensorSymbolForm lam ξ H) := by
        rw [ofReal_tensorSymbolForm hlam, hC, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-! ## Part 6: the box in an adapted frame -/

theorem setLIntegral_Icc_ofReal {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {a b : ℝ}
    (hab : a ≤ b) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc)
      (Filter.Eventually.of_forall fun x => hf0 x)]

/-- The `y`-integral of the `z`-Gram lower bound. -/
theorem y_integral_lower {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 ≤ x)
    (h00 h11 h22 h01 h02 h12 : ℝ) :
    1 / 200 * ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) + ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2)) ≤
      ∫ y in (-1 : ℝ)..1, (1 / 20 * ((h00 * x ^ 2 + 2 * h01 * x * y + h11 * y ^ 2) ^ 2 +
        ε ^ 4 * h22 ^ 2) + ε ^ 2 * (2 * h02 * x + 2 * h12 * y) ^ 2 / 3) := by
  have hrw : ∀ y : ℝ, 1 / 20 * ((h00 * x ^ 2 + 2 * h01 * x * y + h11 * y ^ 2) ^ 2 +
      ε ^ 4 * h22 ^ 2) + ε ^ 2 * (2 * h02 * x + 2 * h12 * y) ^ 2 / 3 =
      1 / 20 * (h00 * x ^ 2 + (2 * h01 * x) * y + h11 * y ^ 2) ^ 2 + 1 / 20 * (ε ^ 4 * h22 ^ 2) +
        ε ^ 2 / 3 * (2 * h02 * x + (2 * h12) * y + 0 * y ^ 2) ^ 2 := fun y => by ring
  simp_rw [hrw]
  have I1 : ∫ y in (-1 : ℝ)..1, 1 / 20 * (h00 * x ^ 2 + (2 * h01 * x) * y + h11 * y ^ 2) ^ 2 =
      1 / 20 * (2 * 1 * (h00 * x ^ 2) ^ 2 + 2 / 3 * 1 ^ 3 * (2 * (h00 * x ^ 2) * h11 +
        (2 * h01 * x) ^ 2) + 2 / 5 * 1 ^ 5 * h11 ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_sq_quad]
  have I2 : ∫ y in (-1 : ℝ)..1, 1 / 20 * (ε ^ 4 * h22 ^ 2) = 2 * (1 / 20 * (ε ^ 4 * h22 ^ 2)) := by
    simp; ring
  have I3 : ∫ y in (-1 : ℝ)..1, ε ^ 2 / 3 * (2 * h02 * x + (2 * h12) * y + 0 * y ^ 2) ^ 2 =
      ε ^ 2 / 3 * (2 * 1 * (2 * h02 * x) ^ 2 + 2 / 3 * 1 ^ 3 * (2 * (2 * h02 * x) * 0 +
        (2 * h12) ^ 2) + 2 / 5 * 1 ^ 5 * 0 ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_sq_quad]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, I1, I2, I3]
  rotate_left
  all_goals try (apply Continuous.intervalIntegrable; fun_prop)
  have hg := gram_quad_lower one_pos (h00 * x ^ 2) (2 * h01 * x) h11
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hx4 : 1 ≤ x ^ 4 := by nlinarith
  have he2 : ε ^ 4 ≤ ε ^ 2 := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ε]
  have he4 : 0 ≤ ε ^ 4 := by positivity
  have hsq1 : h00 ^ 2 ≤ (h00 * x ^ 2) ^ 2 := by nlinarith [sq_nonneg h00]
  have hsq2 : h01 ^ 2 ≤ (h01 * x) ^ 2 := by nlinarith [sq_nonneg h01]
  have hsq3 : h02 ^ 2 ≤ (h02 * x) ^ 2 := by nlinarith [sq_nonneg h02]
  norm_num at hg ⊢
  nlinarith [sq_nonneg h22, sq_nonneg h12, sq_nonneg h02, sq_nonneg h11,
    mul_nonneg he4 (sq_nonneg h02),
    mul_nonneg he4 (sq_nonneg h12), mul_nonneg (sub_nonneg.2 he2) (sq_nonneg h02),
    mul_nonneg (sub_nonneg.2 he2) (sq_nonneg h12), sq_nonneg (h02 * x), sq_nonneg (h01 * x)]

/-- The box `[1, 2] × [-1, 1] × [-ε, ε]` in frame coordinates. -/
def frameBox (ε : ℝ) : Set E3 :=
  {w | w 0 ∈ Set.Icc 1 2 ∧ w 1 ∈ Set.Icc (-1) 1 ∧ w 2 ∈ Set.Icc (-ε) ε}

theorem measurableSet_frameBox (ε : ℝ) : MeasurableSet (frameBox ε) := by
  have hc : ∀ i : Fin 3, Measurable fun w : E3 => w i := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable
  have h : frameBox ε =
      (fun w : E3 => w 0) ⁻¹' Set.Icc 1 2 ∩ (fun w : E3 => w 1) ⁻¹' Set.Icc (-1) 1 ∩
      (fun w : E3 => w 2) ⁻¹' Set.Icc (-ε) ε := by
    ext w; simp [frameBox, and_assoc]
  rw [h]
  exact ((measurableSet_Icc.preimage (hc 0)).inter (measurableSet_Icc.preimage (hc 1))).inter
    (measurableSet_Icc.preimage (hc 2))

/-- **Lower bound of the box integral** in an orthonormal frame `b` with `ξ = ‖ξ‖ b₂`, for a
window `ε ≤ 1` with `π² ‖ξ‖² ε² ≤ λ`. Here `hₐ꜀ = ⟨H bₐ, b꜀⟩`. -/
theorem box_lower {lam : ℝ} (hlam : 0 < lam) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {ξ : E3} (hξ : ξ = ‖ξ‖ • b 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hεξ : π ^ 2 * ‖ξ‖ ^ 2 * ε ^ 2 ≤ lam) :
    ENNReal.ofReal (ε / (100 * Real.exp 1) *
      ((bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
        ε ^ 4 * (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2))) ≤
      ∫⁻ u, (b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H) u := by
  set h00 := bil H (b 0) (b 0); set h11 := bil H (b 1) (b 1); set h22 := bil H (b 2) (b 2)
  set h01 := bil H (b 0) (b 1); set h02 := bil H (b 0) (b 2); set h12 := bil H (b 1) (b 2)
  set g : ℝ → ℝ → ℝ → ℝ := fun x y z => (h00 * x ^ 2 + 2 * h01 * x * y + h11 * y ^ 2) +
    (2 * h02 * x + 2 * h12 * y) * z + h22 * z ^ 2 with hg
  have hS : MeasurableSet (b.repr ⁻¹' frameBox ε) :=
    (measurableSet_frameBox ε).preimage b.repr.continuous.measurable
  have hF : Measurable ((b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H)) :=
    (measurable_boxWeight lam ξ H).indicator hS
  rw [← b.repr.symm.measurePreserving.lintegral_comp hF,
    lintegral_E3 (fun w => (b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H) (b.repr.symm w))
      (hF.comp b.repr.symm.continuous.measurable)]
  -- pointwise lower bound on the box
  have hpt : ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Set.Icc (-ε) ε,
      ENNReal.ofReal (Real.exp (-1) * g x y z ^ 2) ≤
        (b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H) (b.repr.symm !₂[x, y, z]) := by
    intro x hx y hy z hz
    have hmem : b.repr.symm !₂[x, y, z] ∈ b.repr ⁻¹' frameBox ε := by
      simp only [Set.mem_preimage, LinearIsometryEquiv.apply_symm_apply, frameBox,
        Set.mem_ofPred_eq]
      simpa using ⟨hx, hy, hz⟩
    rw [Set.indicator_of_mem hmem, boxWeight]
    refine ENNReal.ofReal_le_ofReal ?_
    have hin : inner ℝ (b.repr.symm !₂[x, y, z]) ξ = ‖ξ‖ * z := by
      conv_lhs => rw [hξ]
      rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
      simp
    have hbil : bil H (b.repr.symm !₂[x, y, z]) (b.repr.symm !₂[x, y, z]) = g x y z := by
      rw [bil_frame3 hH]; simp [hg]; ring
    rw [hin, hbil]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Real.exp_le_exp]
    have hz2 : z ^ 2 ≤ ε ^ 2 := by nlinarith [hz.1, hz.2]
    have : π ^ 2 * (‖ξ‖ * z) ^ 2 ≤ lam := by
      calc π ^ 2 * (‖ξ‖ * z) ^ 2 = π ^ 2 * ‖ξ‖ ^ 2 * z ^ 2 := by ring
        _ ≤ π ^ 2 * ‖ξ‖ ^ 2 * ε ^ 2 := by gcongr
        _ ≤ lam := hεξ
    rw [neg_mul, neg_div, neg_le_neg_iff, div_le_one hlam]; exact this
  -- the z-integral
  have hz : ∀ x y : ℝ, ENNReal.ofReal (Real.exp (-1) * (2 * ε * (1 / 20 *
      ((h00 * x ^ 2 + 2 * h01 * x * y + h11 * y ^ 2) ^ 2 + ε ^ 4 * h22 ^ 2) +
        ε ^ 2 * (2 * h02 * x + 2 * h12 * y) ^ 2 / 3))) ≤
      ∫⁻ z in Set.Icc (-ε) ε, ENNReal.ofReal (Real.exp (-1) * g x y z ^ 2) := by
    intro x y
    rw [setLIntegral_Icc_ofReal (by fun_prop) (fun z => by positivity) (by linarith),
      intervalIntegral.integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := integral_sq_quad ε (h00 * x ^ 2 + 2 * h01 * x * y + h11 * y ^ 2)
      (2 * h02 * x + 2 * h12 * y) h22
    simp only [hg]
    rw [this]
    exact gram_quad_lower hε0 _ _ _
  -- the y-integral
  have hy : ∀ x ∈ Set.Icc (1 : ℝ) 2, ENNReal.ofReal (ε / (100 * Real.exp 1) *
      ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) + ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2))) ≤
      ∫⁻ y in Set.Icc (-1 : ℝ) 1, ∫⁻ z in Set.Icc (-ε) ε,
        ENNReal.ofReal (Real.exp (-1) * g x y z ^ 2) := by
    intro x hx
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc fun y _ => hz x y)
    rw [setLIntegral_Icc_ofReal (by fun_prop) (fun y => by positivity) (by norm_num),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hl := y_integral_lower hε0 hε1 hx.1 h00 h11 h22 h01 h02 h12
    have he : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
    rw [he]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc ε / (100 * Real.exp 1) * ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) +
          ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2))
        = (Real.exp 1)⁻¹ * (2 * ε * (1 / 200 * ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) +
            ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2)))) := by field_simp; ring
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (ε / (100 * Real.exp 1) *
        ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) + ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2)))
      = ∫⁻ x in Set.Icc (1 : ℝ) 2, ENNReal.ofReal (ε / (100 * Real.exp 1) *
        ((h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) + ε ^ 4 * (h22 ^ 2 + 2 * h02 ^ 2 + 2 * h12 ^ 2))) := by
        rw [setLIntegral_const, Real.volume_Icc]; norm_num
    _ ≤ ∫⁻ x in Set.Icc (1 : ℝ) 2, ∫⁻ y in Set.Icc (-1 : ℝ) 1, ∫⁻ z in Set.Icc (-ε) ε,
          ENNReal.ofReal (Real.exp (-1) * g x y z ^ 2) := setLIntegral_mono' measurableSet_Icc hy
    _ ≤ ∫⁻ x in Set.Icc (1 : ℝ) 2, ∫⁻ y in Set.Icc (-1 : ℝ) 1, ∫⁻ z in Set.Icc (-ε) ε,
          (b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H) (b.repr.symm !₂[x, y, z]) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
        exact setLIntegral_mono' measurableSet_Icc fun z hz => hpt x hx y hy z hz
    _ ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z,
          (b.repr ⁻¹' frameBox ε).indicator (boxWeight lam ξ H) (b.repr.symm !₂[x, y, z]) := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
        exact setLIntegral_le_lintegral _ _

/-! ## Part 7: the augmented symbol is elliptic on all of `Sym²(ℝ³)` -/

theorem bil_smul_right (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) (c : ℝ) :
    bil H u (c • v) = c * bil H u v := by
  rw [bil_eq_lin, bil_eq_lin, map_smul, inner_smul_right]

theorem tensorSymbolForm_nonneg (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ tensorSymbolForm lam ξ H :=
  integral_nonneg (tensorIntegrand_nonneg lam ξ H)

/-- In a frame with `ξ = ‖ξ‖ b₂` and `b₀` horizontal, for a window `ε ≤ 1` with
`π² ‖ξ‖² ε² ≤ λ`: `√(π/λ) ε (T + ε⁴ N) / (64800 e⁷) ≤ ⟨σ₂(ξ) H, H⟩`, where `T` is the
tangential and `N` the normal part of `‖H‖²_F`. -/
theorem tensorSymbolForm_frame_lower {lam : ℝ} (hlam : 0 < lam) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (b : OrthonormalBasis (Fin 3) ℝ E3) (hb0 : b 0 2 = 0) {ξ : E3}
    (hξ : ξ = ‖ξ‖ • b 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεξ : π ^ 2 * ‖ξ‖ ^ 2 * ε ^ 2 ≤ lam) :
    √(π / lam) * ε *
      ((bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
        ε ^ 4 * (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2)) /
      (64800 * Real.exp 7) ≤ tensorSymbolForm lam ξ H := by
  set K := (bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
    ε ^ 4 * (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2) with hK
  have hS : MeasurableSet (b.repr ⁻¹' frameBox ε) :=
    (measurableSet_frameBox ε).preimage b.repr.continuous.measurable
  have hSr : ∀ u ∈ b.repr ⁻¹' frameBox ε,
      1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 6 := by
    intro u hu
    simp only [Set.mem_preimage, frameBox, Set.mem_ofPred_eq, Set.mem_Icc] at hu
    have hsymm : b.repr.symm (b.repr u) = u := LinearIsometryEquiv.symm_apply_apply _ _
    have h1 := horiz_ge hb0 (b.repr u)
    have h2 := repr_frame_sq b (b.repr u)
    rw [hsymm] at h1 h2
    simp only [Fin.sum_univ_three] at h2
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hu
    constructor
    · nlinarith
    · nlinarith
  have h1 := box_lower hlam hH b hξ hε0 hε1 hεξ
  have h2 := lintegral_region_le hlam ξ H _ hS hSr
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (tensorSymbolForm_nonneg lam ξ H))] at h3
  have hsq : 0 < √(π / lam) := Real.sqrt_pos.2 (by positivity)
  have he : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
  rw [he, div_le_iff₀ (by positivity)]
  rw [← hK] at h3
  have hK0 : 0 ≤ K := by positivity
  calc √(π / lam) * ε * K = √(π / lam) * (100 * Real.exp 1) * (ε * K / (100 * Real.exp 1)) := by
        field_simp
    _ ≤ √(π / lam) * (100 * Real.exp 1) *
          (648 * Real.exp 6 / √(π / lam) * tensorSymbolForm lam ξ H) := by
        gcongr; rw [div_mul_eq_mul_div] at h3; exact h3
    _ = tensorSymbolForm lam ξ H * (64800 * (Real.exp 1 * Real.exp 6)) := by
        field_simp; ring

/-- Elementary inequality behind the penalty step:
`m³ (1 + X²)^{3/2} ≤ π X³` when `0 < m ≤ min 1 X`. -/
theorem penalty_key {m X : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hmX : m ≤ X) :
    m ^ 3 * ((1 + X ^ 2) * √(1 + X ^ 2)) ≤ π * X ^ 3 := by
  have hpi : 3 < π := Real.pi_gt_three
  have hX0 : 0 < X := hm0.trans_le hmX
  have hm3 : 0 < m ^ 3 := pow_pos hm0 3
  rcases le_or_gt 1 X with h1 | h1
  · have hs : √(1 + X ^ 2) ≤ 3 / 2 * X := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hq : 1 + X ^ 2 ≤ 2 * X ^ 2 := by nlinarith
    have hm31 : m ^ 3 ≤ 1 := pow_le_one₀ hm0.le hm1
    calc m ^ 3 * ((1 + X ^ 2) * √(1 + X ^ 2)) ≤ 1 * ((2 * X ^ 2) * (3 / 2 * X)) := by
          gcongr
      _ = 3 * X ^ 3 := by ring
      _ ≤ π * X ^ 3 := by gcongr
  · have hs : √(1 + X ^ 2) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have hq : 1 + X ^ 2 ≤ 2 := by nlinarith
    have hm3X : m ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hm0.le hmX 3
    calc m ^ 3 * ((1 + X ^ 2) * √(1 + X ^ 2)) ≤ X ^ 3 * (2 * (3 / 2)) := by gcongr
      _ = 3 * X ^ 3 := by ring
      _ ≤ π * X ^ 3 := by gcongr

/-- The constant of the augmented ellipticity bound: `min (√π / (64800 e⁷)) (min 1 (√λ/π))³ / 2`. -/
def augConst (lam : ℝ) : ℝ := min (√π / (64800 * Real.exp 7)) (min 1 (√lam / π) ^ 3 / 2)

theorem augConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < augConst lam := by
  unfold augConst
  refine lt_min (by positivity) (div_pos (pow_pos (lt_min one_pos (by positivity)) 3) two_pos)

/-- **Augmented solenoidal tensor ellipticity (symbol form, BR-10b).** For every `λ > 0`, every
frequency `ξ ∈ ℝ³` and EVERY symmetric `3 × 3` matrix `H` (no solenoidal condition `H ξ = 0`):
`c(λ) ‖H‖²_F / √(λ + π² ‖ξ‖²) ≤ ⟨σ₂(ξ) H, H⟩ + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
with `c(λ) = augConst λ > 0`. -/
theorem tensor_symbol_augmented_lower {lam : ℝ} (hlam : 0 < lam)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) (ξ : E3) :
    augConst lam / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      tensorSymbolForm lam ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  obtain ⟨b, hb0, hξ⟩ := exists_frame ξ
  set X := ‖ξ‖ with hX
  set A := √(lam + π ^ 2 * X ^ 2) with hA
  set T := bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2 with hT
  set N := bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2 with hN
  set M := bil H (b 0) (b 2) ^ 2 + bil H (b 1) (b 2) ^ 2 + bil H (b 2) (b 2) ^ 2 with hM
  have hfrob : frob H = T + N := frob_frame3 hH b
  have hmul : mulVecSq H ξ = X ^ 2 * M := by
    rw [mulVecSq_eq_frame H b ξ, Fin.sum_univ_three]
    conv_lhs => rw [hξ]
    simp only [bil_smul_right]
    rw [hM]; ring
  have hT0 : 0 ≤ T := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hNM : N ≤ 2 * M := by rw [hN, hM]; nlinarith [sq_nonneg (bil H (b 2) (b 2))]
  have hX0 : 0 ≤ X := norm_nonneg _
  have hApos : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hQ0 := tensorSymbolForm_nonneg lam ξ H
  have hpen0 : 0 ≤ mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) := by rw [hmul]; positivity
  have hc1 : augConst lam ≤ √π / (64800 * Real.exp 7) := min_le_left _ _
  have hsqrt : √(π / lam) = √π / √lam := Real.sqrt_div' π hlam.le
  have hlamA : √lam ≤ A := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X, Real.pi_pos])
  have hslam : 0 < √lam := Real.sqrt_pos.2 hlam
  rw [hfrob]
  by_cases hc : π * X ≤ √lam
  · -- low frequency: window `ε = 1`
    have hεξ : π ^ 2 * X ^ 2 * 1 ^ 2 ≤ lam := by
      have := mul_self_le_mul_self (by positivity) hc
      rw [Real.mul_self_sqrt hlam.le] at this; nlinarith
    have hQ := tensorSymbolForm_frame_lower hlam hH b hb0 hξ one_pos le_rfl hεξ
    simp only [one_pow, one_mul, mul_one] at hQ
    have hk : augConst lam / A ≤ √(π / lam) / (64800 * Real.exp 7) := by
      calc augConst lam / A ≤ √π / (64800 * Real.exp 7) / A := by gcongr
        _ ≤ √π / (64800 * Real.exp 7) / √lam := by gcongr
        _ = √(π / lam) / (64800 * Real.exp 7) := by rw [hsqrt]; ring
    calc augConst lam / A * (T + N) ≤ √(π / lam) / (64800 * Real.exp 7) * (T + N) := by gcongr
      _ = √(π / lam) * (T + N) / (64800 * Real.exp 7) := by ring
      _ ≤ tensorSymbolForm lam ξ H := hQ
      _ ≤ _ := le_add_of_nonneg_right hpen0
  · -- high frequency: window `ε = √λ / (π ‖ξ‖)`, penalty for the normal part
    push Not at hc
    have hXpos : 0 < X := by
      by_contra h; push Not at h
      have : X = 0 := le_antisymm h hX0
      rw [this, mul_zero] at hc; linarith
    set ε := √lam / (π * X) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; exact hc.le
    have hεξ : π ^ 2 * X ^ 2 * ε ^ 2 ≤ lam := by
      rw [hε, div_pow, Real.sq_sqrt hlam.le]; field_simp; rfl
    have hQ := tensorSymbolForm_frame_lower hlam hH b hb0 hξ hε0 hε1 hεξ
    have hπX : π * X ≤ A := by
      rw [hA]; refine Real.le_sqrt_of_sq_le ?_; nlinarith [sq_nonneg X]
    have hsε : √π / A ≤ √(π / lam) * ε := by
      rw [hsqrt, hε]
      calc √π / A ≤ √π / (π * X) := by gcongr
        _ = √π / √lam * (√lam / (π * X)) := by field_simp
    have hTQ : augConst lam / A * T ≤ tensorSymbolForm lam ξ H := by
      have hε4 : 0 ≤ ε ^ 4 * N := by positivity
      calc augConst lam / A * T ≤ √π / (64800 * Real.exp 7) / A * T := by gcongr
        _ = √π / A * T / (64800 * Real.exp 7) := by ring
        _ ≤ √(π / lam) * ε * T / (64800 * Real.exp 7) := by gcongr
        _ ≤ √(π / lam) * ε * (T + ε ^ 4 * N) / (64800 * Real.exp 7) := by gcongr; linarith
        _ ≤ _ := hQ
    set m := min 1 (√lam / π) with hm
    have hm0 : 0 < m := lt_min one_pos (by positivity)
    have hm1 : m ≤ 1 := min_le_left _ _
    have hmX : m ≤ X := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have hc2 : augConst lam ≤ m ^ 3 / 2 := min_le_right _ _
    have hkey := penalty_key hm0 hm1 hmX
    have hNpen : augConst lam / A * N ≤ mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) := by
      set S := (1 + X ^ 2) * √(1 + X ^ 2) with hS
      have hs1 : 0 < S := by positivity
      rw [hmul]
      calc augConst lam / A * N ≤ m ^ 3 / 2 / (π * X) * N := by gcongr
        _ ≤ X ^ 2 / (2 * S) * N := by
            refine mul_le_mul_of_nonneg_right ?_ hN0
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc m ^ 3 / 2 * (2 * S) = m ^ 3 * S := by ring
              _ ≤ π * X ^ 3 := hkey
              _ = X ^ 2 * (π * X) := by ring
        _ ≤ X ^ 2 / (2 * S) * (2 * M) := by gcongr
        _ = X ^ 2 * M / S := by field_simp
    calc augConst lam / A * (T + N) = augConst lam / A * T + augConst lam / A * N := by ring
      _ ≤ _ := add_le_add hTQ hNpen

end MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
