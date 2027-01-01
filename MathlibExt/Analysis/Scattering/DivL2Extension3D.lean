/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D
public import MathlibExt.Analysis.Scattering.ScatStarSolBound3D
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The weighted divergence on `L²` fields (tensor rigidity step 4f, REVIEW_1714 W3)

`#1714` (`FrozenHodgeGrad3D`) proves H-zero and H-first for `C¹` compactly supported fields,
where `δ_F u` is a compactly supported continuous function and `negSob1 F` (the repo's
`H⁻¹_F`, weight `⟨ζ⟩⁻²`) is defined. `#1713` (`ScatStarSolBound3D`) needs them for every `L²`
field, where `δ_F u` is only a distribution. This file supplies, in box `j`'s linearised chart
(`ℝ³`, Lebesgue measure):

* **The type.** `Hm1F F = L²(ℝ³, ⟨ζ⟩⁻² dν; ℂ³)`, the Fourier side of `H⁻¹_F` for 3-vector
  divergences. `toHm1` sends `g ∈ L¹ ∩ L²` to `𝓕 g`, and `norm_sq_toHm1` says
  `‖toHm1 g‖² = Σ_l negSob1 F (g l)`: the norm of `Hm1F` *is* the repo's `H⁻¹_F`. We take this
  Fourier-side norm as the definition of `‖·‖_{(H¹_{F,j})*}` (ruling 6.1); the identification
  with the operator dual norm of `H¹_F` is not proved here.
* **The dense class.** `C1c`, the `C¹` compactly supported fields `Fin 6 → ℝ³ → ℂ`, with
  `toL2 : C1c →ₗ L²(ℝ³; Sym⁶)`; `denseRange_toL2` (from Mathlib's smooth approximation).
* **The extension.** `extendL T` extends any linear `T : C1c → G` (`G` complete) with
  `‖T s‖ ≤ C ‖s‖` to a continuous map on `L²`, with the same bound (`norm_extendL_le`);
  `le_of_le_on_C1c` carries an inequality between continuous functions of `u` from `C1c` to `L²`;
  `eq_of_eq_on_C1c` does the same for identities between continuous linear maps.
* **`δ_F` on `L²`.** `errOpL c d` is the continuous extension of `u ↦ errOp c d u` (4e-i's
  general first-order operator `Σ c ∂u + Σ d u`, which covers `φ_j δ_F`, `(δ_j − δ_F)` and the
  zeroth-order terms) from `C1c` to `L² → Hm1F`, with `norm_errOpL_le`:
  `‖errOpL w‖ ≤ √(3 (216 (A² + A₁²/F²) + 12 A₂²/F²)) ‖w‖`, from `#1714`/4e-op-F's
  `negSob1_errOp_le` (global coefficient bounds `|c| ≤ A`, `|∂c| ≤ A₁`, `|d| ≤ A₂`).
* **The `#1713` shapes on `L²`.** `norm_errOpL_le_split` (the H-first split with an `x_j/F`
  part), `hFirst_of_errOpL` (exactly `#1713`'s `HFirst` for `L²` fields, absorbing `x_j/F ≤ 1/R`,
  REVIEW_1714 W2), `norm_errOpL_zero_le` and `hZero_of_errOpL` (exactly `HZero`).
* **`δ_j` on `L²` and W5.** `frozenDivL hp : L² →L Hm1F` is the frozen `δ_j` as the multiplier
  `ŵ ↦ δ̂_j ŵ`, with `norm_frozenDivL`: `‖δ_j w‖ = √divNegSq w` for every `L²` field (so `froz`
  and `div` use one `hj`), and `frozenDivL_smooth`: on smooth compactly supported fields it is
  `toHm1 (divScatCurvedOp …)`. `eq_of_eq_on_smooth` checks identities on that class.
  `cutL φ` is `u ↦ φ u` on `L²` (`‖φ w‖ ≤ M ‖w‖`), so `φ_j u` makes sense for `u ∈ L²`.
* **Box norms.** `boxNormsL2` instantiates `#1713`'s `BoxNorms` with `W = ι → Hm1F F`
  (one divergence entry per box, each in its own chart), `cutW j = id`, `hm1 j g = ‖g j‖`, and
  `deltaBox D u j = D j u`; `hm1BoxSq_deltaBox` is ruling 6.1's `Σ_j ‖φ_j δ_F u‖²` on the nose.

## Scope

The coefficient bounds are global (cut-off coefficients, e.g. `χ_j c` with `χ_j = 1` near box
`j`); the caller transports the field into box `j`'s chart (by the isometry `T_j` of
"Assemble solenoidal bound", so every box quantity is Lebesgue in the chart). Not proved here:
the operator-dual-norm form of `Hm1F`, and the pointwise split of `δ_j(φ_j u)` into
`φ_j δ_F u`, zeroth- and first-order parts (the coefficient module's job; `div_of_split` takes it
on smooth fields). No mathematical novelty is claimed: density extension of first-order operators
`L² → H⁻¹` is standard (e.g. Stefanov–Uhlmann–Vasy, J. Anal. Math. 136 (2018)).
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.DivL2Extension3D

open Real MeasureTheory FourierTransform
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 S6 V3 L2S zetaSq zetaSq_pos
  sq_le_zetaSq continuous_zetaSq jw_sq_eq_zetaSq)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (negSob1 integrable_negSob1 negSob1_errOp_le)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (IsBoxFn errOp isBoxFn_errOp dphi
  fourier_add_fn fourier_const_mul_fn)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (memLp_two_fourier)

/-! ## 1. The type `H⁻¹_F` (Fourier side) -/

/-- The dual weight `⟨ζ⟩⁻²`. -/
def hm1Wt (F : ℝ) (ν : E3) : ℝ≥0∞ := ENNReal.ofReal (1 / zetaSq F ν)

/-- `⟨ζ⟩⁻² dν`. -/
abbrev hm1Meas (F : ℝ) : Measure E3 := volume.withDensity (hm1Wt F)

/-- **`H⁻¹_F` for 3-vector divergences**, on the Fourier side: `L²(ℝ³, ⟨ζ⟩⁻² dν; ℂ³)`. -/
abbrev Hm1F (F : ℝ) := Lp (α := E3) V3 2 (hm1Meas F)

lemma measurable_hm1Wt (F : ℝ) : Measurable (hm1Wt F) :=
  ENNReal.measurable_ofReal.comp ((continuous_zetaSq F).measurable.const_div 1)

lemma hm1Meas_le {F : ℝ} (hF : 0 < F) : hm1Meas F ≤ ENNReal.ofReal (1 / F ^ 2) • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun ν => ENNReal.ofReal_le_ofReal
    (one_div_le_one_div_of_le (by positivity) (sq_le_zetaSq F ν)))

lemma memLp_hm1 {F : ℝ} (hF : 0 < F) {f : E3 → V3} (hf : MemLp f 2 volume) :
    MemLp f 2 (hm1Meas F) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (hm1Meas_le hF)

lemma integral_hm1Meas {F : ℝ} (hF : 0 < F) (g : E3 → ℝ) :
    ∫ ν, g ν ∂hm1Meas F = ∫ ν, (1 / zetaSq F ν) * g ν := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_hm1Wt F)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext ν
  have := zetaSq_pos hF ν
  rw [hm1Wt, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma norm_sq_eq_integral_hm1 {F : ℝ} (f : Hm1F F) : ‖f‖ ^ 2 = ∫ ν, ‖f ν‖ ^ 2 ∂hm1Meas F := by
  have h := @norm_sq_eq_re_inner ℂ (Hm1F F) _ _ _ f
  rw [h, MeasureTheory.L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rw [integral_ofReal, RCLike.ofReal_re]

/-- `L¹ ∩ L²` componentwise (the functions `toHm1` takes). -/
structure L12 (g : Fin 3 → E3 → ℂ) : Prop where
  int : ∀ l, Integrable (g l)
  memLp : ∀ l, MemLp (g l) 2

lemma L12.of_isBoxFn {g : Fin 3 → E3 → ℂ} (h : ∀ l, IsBoxFn (g l)) : L12 g :=
  ⟨fun l => (h l).integrable, fun l => (h l).memLp⟩

/-- The componentwise Fourier transform of a 3-vector function. -/
def fourierVec (g : Fin 3 → E3 → ℂ) (ν : E3) : V3 := WithLp.toLp 2 (fun l => 𝓕 (g l) ν)

/-- `x ↦ x • e_l`, as a continuous linear map `ℂ → ℂ³`. -/
def embC (l : Fin 3) : ℂ →L[ℂ] V3 :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single l 1)

lemma fourierVec_eq_sum (g : Fin 3 → E3 → ℂ) :
    fourierVec g = ∑ l, (embC l) ∘ (𝓕 (g l)) := by
  funext ν
  ext i
  simp [fourierVec, embC, Finset.sum_apply, Pi.single_apply]

lemma memLp_fourierVec {g : Fin 3 → E3 → ℂ} (hg : L12 g) : MemLp (fourierVec g) 2 volume := by
  rw [fourierVec_eq_sum]
  exact memLp_finsetSum' _ fun l _ =>
    (embC l).comp_memLp' (memLp_two_fourier (hg.int l) (hg.memLp l))

lemma norm_sq_fourierVec (g : Fin 3 → E3 → ℂ) (ν : E3) :
    ‖fourierVec g ν‖ ^ 2 = ∑ l, ‖𝓕 (g l) ν‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- **`g ∈ L¹ ∩ L²` as an element of `H⁻¹_F`**: its Fourier transform. -/
def toHm1 {F : ℝ} (hF : 0 < F) (g : Fin 3 → E3 → ℂ) (hg : L12 g) : Hm1F F :=
  (memLp_hm1 hF (memLp_fourierVec hg)).toLp _

lemma toHm1_ae {F : ℝ} (hF : 0 < F) {g : Fin 3 → E3 → ℂ} (hg : L12 g) :
    (toHm1 hF g hg : E3 → V3) =ᵐ[hm1Meas F] fourierVec g :=
  MemLp.coeFn_toLp _

lemma toHm1_congr {F : ℝ} (hF : 0 < F) {g g' : Fin 3 → E3 → ℂ} (h : g = g') (hg : L12 g)
    (hg' : L12 g') : toHm1 hF g hg = toHm1 hF g' hg' := by
  subst h; rfl

/-- **The norm of `Hm1F` is the repo's `H⁻¹_F`**: `‖toHm1 g‖² = Σ_l negSob1 F (g l)`. -/
theorem norm_sq_toHm1 {F : ℝ} (hF : 0 < F) (g : Fin 3 → E3 → ℂ) (hg : L12 g) :
    ‖toHm1 hF g hg‖ ^ 2 = ∑ l, negSob1 F (g l) := by
  rw [norm_sq_eq_integral_hm1]
  rw [integral_congr_ae ((toHm1_ae hF hg).mono fun ν h => by rw [h]), integral_hm1Meas hF]
  simp_rw [norm_sq_fourierVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ => ?_]
  · refine Finset.sum_congr rfl fun l _ => ?_
    unfold negSob1
    simp_rw [jw_sq_eq_zetaSq]
  · have := integrable_negSob1 hF (hg.int l) (hg.memLp l)
    simp_rw [jw_sq_eq_zetaSq] at this
    exact this

lemma L12.add {g h : Fin 3 → E3 → ℂ} (hg : L12 g) (hh : L12 h) :
    L12 (fun l x => g l x + h l x) :=
  ⟨fun l => (hg.int l).add (hh.int l), fun l => (hg.memLp l).add (hh.memLp l)⟩

lemma L12.const_mul {g : Fin 3 → E3 → ℂ} (hg : L12 g) (a : ℂ) : L12 (fun l x => a * g l x) :=
  ⟨fun l => (hg.int l).const_mul a, fun l => (hg.memLp l).const_mul a⟩

theorem toHm1_add {F : ℝ} (hF : 0 < F) {g h : Fin 3 → E3 → ℂ} (hg : L12 g) (hh : L12 h) :
    toHm1 hF (fun l x => g l x + h l x) (hg.add hh) = toHm1 hF g hg + toHm1 hF h hh := by
  refine Lp.ext ?_
  filter_upwards [toHm1_ae hF (hg.add hh), toHm1_ae hF hg, toHm1_ae hF hh,
    Lp.coeFn_add (toHm1 hF g hg) (toHm1 hF h hh)] with ν h1 h2 h3 h4
  rw [h4, h1, Pi.add_apply, h2, h3]
  ext i
  simp [fourierVec, fourier_add_fn (hg.int i) (hh.int i)]

theorem toHm1_const_mul {F : ℝ} (hF : 0 < F) {g : Fin 3 → E3 → ℂ} (hg : L12 g) (a : ℂ) :
    toHm1 hF (fun l x => a * g l x) (hg.const_mul a) = a • toHm1 hF g hg := by
  refine Lp.ext ?_
  filter_upwards [toHm1_ae hF (hg.const_mul a), toHm1_ae hF hg,
    Lp.coeFn_smul a (toHm1 hF g hg)] with ν h1 h2 h3
  rw [h3, h1, Pi.smul_apply, h2]
  ext i
  simp [fourierVec, fourier_const_mul_fn]

/-! ## 2. The dense class `C¹_c` of fields and its image in `L²(ℝ³; Sym⁶)` -/

/-- `C¹` compactly supported symmetric 2-tensor fields (components in the `Sym⁶` basis). -/
def C1c : Submodule ℂ (Fin 6 → E3 → ℂ) where
  carrier := {u | ∀ i, ContDiff ℝ 1 (u i) ∧ HasCompactSupport (u i)}
  add_mem' {_ _} hu hv i := ⟨(hu i).1.add (hv i).1, (hu i).2.add (hv i).2⟩
  zero_mem' _ := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' a _ hu i := ⟨(hu i).1.const_smul a, (hu i).2.smul_left (f := fun _ : E3 => a)⟩

lemma mem_C1c {u : Fin 6 → E3 → ℂ} :
    u ∈ C1c ↔ ∀ i, ContDiff ℝ 1 (u i) ∧ HasCompactSupport (u i) := Iff.rfl

/-- A field as an `S6`-valued function. -/
def vec (u : Fin 6 → E3 → ℂ) (x : E3) : S6 := WithLp.toLp 2 (fun i => u i x)

/-- `x ↦ x • e_i`, as a continuous linear map `ℂ → Sym⁶`. -/
def embS (i : Fin 6) : ℂ →L[ℂ] S6 :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single i 1)

lemma vec_eq_sum (u : Fin 6 → E3 → ℂ) : vec u = ∑ i, (embS i) ∘ (u i) := by
  funext x
  ext i
  simp [vec, embS, Finset.sum_apply, Pi.single_apply]

lemma memLp_vec (u : C1c) : MemLp (vec u) 2 volume := by
  rw [vec_eq_sum]
  exact memLp_finsetSum' _ fun i _ =>
    (embS i).comp_memLp' ((u.2 i).1.continuous.memLp_of_hasCompactSupport (u.2 i).2)

/-- **`C¹_c ⊆ L²`**. -/
def toL2 : C1c →ₗ[ℂ] L2S where
  toFun u := (memLp_vec u).toLp _
  map_add' u v := by
    change (memLp_vec (u + v)).toLp _ = (memLp_vec u).toLp _ + (memLp_vec v).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => by ext i; rfl)
  map_smul' a u := by
    change (memLp_vec (a • u)).toLp _ = a • (memLp_vec u).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => by ext i; rfl)

lemma toL2_ae (u : C1c) : (toL2 u : E3 → S6) =ᵐ[volume] vec u := (memLp_vec u).coeFn_toLp

/-- `‖u‖²_{L²} = Σ_i ∫ |u_i|²` on `C¹_c`. -/
theorem norm_sq_toL2 (u : C1c) : ‖toL2 u‖ ^ 2 = ∑ i, ∫ x, ‖(u : Fin 6 → E3 → ℂ) i x‖ ^ 2 := by
  rw [FrozenHodgeGrad3D.norm_sq_eq_integral,
    integral_congr_ae ((toL2_ae u).mono fun x h => by rw [h])]
  simp_rw [vec, EuclideanSpace.norm_sq_eq]
  exact integral_finsetSum _ fun i _ =>
    (((u.2 i).1.continuous.memLp_of_hasCompactSupport (u.2 i).2).integrable_norm_pow
      two_ne_zero)

/-- **`C¹_c` is dense in `L²(ℝ³; Sym⁶)`** (Mathlib's smooth compactly supported approximation). -/
theorem denseRange_toL2 : DenseRange toL2 := by
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E3) (F := S6)
    (μ := volume) (p := 2) ENNReal.ofNat_ne_top).mono ?_
  rintro f ⟨g, hfg, hgc, hgd⟩
  have hu : (fun i x => (g x).ofLp i : Fin 6 → E3 → ℂ) ∈ C1c := mem_C1c.2 fun i =>
    ⟨((EuclideanSpace.proj i : S6 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (hgd.of_le (by norm_cast)),
     hgc.comp_left (g := fun y : S6 => y.ofLp i) (by simp)⟩
  refine ⟨⟨_, hu⟩, Lp.ext ?_⟩
  filter_upwards [toL2_ae ⟨_, hu⟩, hfg] with x h1 h2
  rw [h1, h2]; rfl

/-! ## 3. Extension by density -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **The continuous extension** of a linear map on `C¹_c` fields to `L²`. -/
def extendL (T : C1c →ₗ[ℂ] G) : L2S →L[ℂ] G := T.extendOfNorm toL2

theorem extendL_toL2 {T : C1c →ₗ[ℂ] G} {C : ℝ} (hT : ∀ s, ‖T s‖ ≤ C * ‖toL2 s‖) (s : C1c) :
    extendL T (toL2 s) = T s :=
  LinearMap.extendOfNorm_eq denseRange_toL2 ⟨C, hT⟩ s

/-- The extension keeps the bound, for every `L²` field. -/
theorem norm_extendL_le {T : C1c →ₗ[ℂ] G} {C : ℝ} (hT : ∀ s, ‖T s‖ ≤ C * ‖toL2 s‖)
    (w : L2S) : ‖extendL T w‖ ≤ C * ‖w‖ :=
  LinearMap.norm_extendOfNorm_apply_le denseRange_toL2 C hT w

/-- **Density for inequalities**: an inequality between continuous functions of the field that
holds on `C¹_c` holds on all of `L²`. -/
theorem le_of_le_on_C1c {f g : L2S → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s : C1c, f (toL2 s) ≤ g (toL2 s)) (w : L2S) : f w ≤ g w :=
  denseRange_toL2.induction_on w (isClosed_le hf hg) h

omit [CompleteSpace G] in
/-- **Density for identities** between continuous linear maps. -/
theorem eq_of_eq_on_C1c {P Q : L2S →L[ℂ] G} (h : ∀ s : C1c, P (toL2 s) = Q (toL2 s)) :
    P = Q :=
  ContinuousLinearMap.ext fun w =>
    denseRange_toL2.induction_on w (isClosed_eq P.continuous Q.continuous) h

/-! ## 4. First-order operators `Σ c ∂u + Σ d u` (hence `δ_F`) on `L²` -/

section ErrOp

variable {c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ} {d : Fin 3 → Fin 6 → E3 → ℝ}

lemma coordDeriv_add {f g : E3 → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : Fin 3) (x : E3) :
    coordDeriv k (f + g) x = coordDeriv k f x + coordDeriv k g x := by
  simp [coordDeriv, fderiv_add (hf x) (hg x)]

lemma coordDeriv_smul {f : E3 → ℂ} (hf : Differentiable ℝ f) (a : ℂ) (k : Fin 3) (x : E3) :
    coordDeriv k (a • f) x = a * coordDeriv k f x := by
  simp [coordDeriv, fderiv_const_smul (hf x) a]

lemma errOp_add (u v : C1c) :
    errOp c d ((u + v : C1c) : Fin 6 → E3 → ℂ) =
      fun l x => errOp c d u l x + errOp c d v l x := by
  funext l x
  simp only [errOp, Submodule.coe_add, Pi.add_apply]
  have h : ∀ i k, coordDeriv k ((u : Fin 6 → E3 → ℂ) i + (v : Fin 6 → E3 → ℂ) i) x =
      coordDeriv k ((u : Fin 6 → E3 → ℂ) i) x + coordDeriv k ((v : Fin 6 → E3 → ℂ) i) x :=
    fun i k => coordDeriv_add ((u.2 i).1.differentiable one_ne_zero)
      ((v.2 i).1.differentiable one_ne_zero) k x
  simp only [h, mul_add, Finset.sum_add_distrib]
  ring

lemma errOp_smul (a : ℂ) (u : C1c) :
    errOp c d ((a • u : C1c) : Fin 6 → E3 → ℂ) = fun l x => a * errOp c d u l x := by
  funext l x
  simp only [errOp, Submodule.coe_smul, Pi.smul_apply]
  have h : ∀ i k, coordDeriv k (a • (u : Fin 6 → E3 → ℂ) i) x =
      a * coordDeriv k ((u : Fin 6 → E3 → ℂ) i) x :=
    fun i k => coordDeriv_smul ((u.2 i).1.differentiable one_ne_zero) a k x
  simp only [h, smul_eq_mul, Finset.mul_sum, mul_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

variable (c d)

/-- The `H⁻¹_F` value of `errOp c d u` for `u ∈ C¹_c`, as a linear map. -/
def errOpLin {F : ℝ} (hF : 0 < F) (hc : ∀ j i k, Continuous (c j i k))
    (hd : ∀ j i, Continuous (d j i)) : C1c →ₗ[ℂ] Hm1F F where
  toFun u := toHm1 hF (errOp c d u)
    (L12.of_isBoxFn (isBoxFn_errOp hc hd (fun i => (u.2 i).1) (fun i => (u.2 i).2)))
  map_add' u v := by
    rw [toHm1_congr hF (errOp_add u v) _
      ((L12.of_isBoxFn (isBoxFn_errOp hc hd (fun i => (u.2 i).1) (fun i => (u.2 i).2))).add
        (L12.of_isBoxFn (isBoxFn_errOp hc hd (fun i => (v.2 i).1) (fun i => (v.2 i).2)))),
      toHm1_add]
  map_smul' a u := by
    rw [toHm1_congr hF (errOp_smul a u) _
      ((L12.of_isBoxFn (isBoxFn_errOp hc hd (fun i => (u.2 i).1)
        (fun i => (u.2 i).2))).const_mul a), toHm1_const_mul, RingHom.id_apply]

lemma errOpLin_apply {F : ℝ} (hF : 0 < F) (hc : ∀ j i k, Continuous (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (u : C1c) :
    errOpLin c d hF hc hd u = toHm1 hF (errOp c d u)
      (L12.of_isBoxFn (isBoxFn_errOp hc hd (fun i => (u.2 i).1) (fun i => (u.2 i).2))) := rfl

/-- The squared constant of `negSob1_errOp_le`, summed over the three components. -/
def errConst (F A A₁ A₂ : ℝ) : ℝ := 3 * (216 * (A ^ 2 + A₁ ^ 2 / F ^ 2) + 12 * (A₂ ^ 2 / F ^ 2))

lemma errConst_nonneg (F A A₁ A₂ : ℝ) : 0 ≤ errConst F A A₁ A₂ := by
  unfold errConst; positivity

variable {c d}

/-- On `C¹_c`: `‖errOp c d u‖_{H⁻¹_F} ≤ √errConst ‖u‖`, with global coefficient bounds. -/
theorem norm_errOpLin_le {F A A₁ A₂ : ℝ} (hF : 0 < F) (hc1 : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (h₀ : ∀ j i k x, |c j i k x| ≤ A)
    (h₁ : ∀ j i k x, |dphi (c j i k) k x| ≤ A₁) (h₂ : ∀ j i x, |d j i x| ≤ A₂) (u : C1c) :
    ‖errOpLin c d hF (fun j i k => (hc1 j i k).continuous) hd u‖ ≤
      √(errConst F A A₁ A₂) * ‖toL2 u‖ := by
  have hsq : ‖errOpLin c d hF (fun j i k => (hc1 j i k).continuous) hd u‖ ^ 2 ≤
      errConst F A A₁ A₂ * ‖toL2 u‖ ^ 2 := by
    rw [errOpLin_apply, norm_sq_toHm1, norm_sq_toL2, errConst, mul_assoc]
    have hb := fun l => negSob1_errOp_le (c := c) (d := d) (u := u) hF hc1 hd
      (fun i => (u.2 i).1) (fun i => (u.2 i).2) (fun j i k x _ => h₀ j i k x)
      (fun j i k x _ => h₁ j i k x) (fun j i x _ => h₂ j i x) l
    calc ∑ l, negSob1 F (errOp c d u l) ≤ ∑ _l : Fin 3,
          (216 * (A ^ 2 + A₁ ^ 2 / F ^ 2) + 12 * (A₂ ^ 2 / F ^ 2)) *
            ∑ i, ∫ x, ‖(u : Fin 6 → E3 → ℂ) i x‖ ^ 2 := Finset.sum_le_sum fun l _ => hb l
      _ = _ := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (toL2 u)),
    ← Real.sqrt_mul (errConst_nonneg _ _ _ _)]
  exact Real.sqrt_le_sqrt hsq

/-- **`errOp c d` on `L²`**: the continuous extension `L²(ℝ³; Sym⁶) → H⁻¹_F`. -/
def errOpL {F A A₁ A₂ : ℝ} (hF : 0 < F) (hc1 : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (_h₀ : ∀ j i k x, |c j i k x| ≤ A)
    (_h₁ : ∀ j i k x, |dphi (c j i k) k x| ≤ A₁) (_h₂ : ∀ j i x, |d j i x| ≤ A₂) :
    L2S →L[ℂ] Hm1F F :=
  extendL (errOpLin c d hF (fun j i k => (hc1 j i k).continuous) hd)

section Bounds

variable {F A A₁ A₂ : ℝ} (hF : 0 < F) (hc1 : ∀ j i k, ContDiff ℝ 1 (c j i k))
  (hd : ∀ j i, Continuous (d j i)) (h₀ : ∀ j i k x, |c j i k x| ≤ A)
  (h₁ : ∀ j i k x, |dphi (c j i k) k x| ≤ A₁) (h₂ : ∀ j i x, |d j i x| ≤ A₂)

include h₀ h₁ h₂ in
/-- `errOpL` is `errOp` on `C¹_c`. -/
theorem errOpL_toL2 (u : C1c) :
    errOpL hF hc1 hd h₀ h₁ h₂ (toL2 u) =
      toHm1 hF (errOp c d u)
        (L12.of_isBoxFn (isBoxFn_errOp (fun j i k => (hc1 j i k).continuous) hd
          (fun i => (u.2 i).1) (fun i => (u.2 i).2))) :=
  extendL_toL2 (norm_errOpLin_le hF hc1 hd h₀ h₁ h₂) u

include h₀ h₁ h₂ in
/-- On `C¹_c`, `‖errOpL u‖² = Σ_l negSob1 F ((errOp c d u)_l)`: the `H⁻¹_F` of `#1714`. -/
theorem norm_sq_errOpL_toL2 (u : C1c) :
    ‖errOpL hF hc1 hd h₀ h₁ h₂ (toL2 u)‖ ^ 2 = ∑ l, negSob1 F (errOp c d u l) := by
  rw [errOpL_toL2, norm_sq_toHm1]

/-- **The bound on every `L²` field.** -/
theorem norm_errOpL_le (w : L2S) :
    ‖errOpL hF hc1 hd h₀ h₁ h₂ w‖ ≤ √(errConst F A A₁ A₂) * ‖w‖ :=
  norm_extendL_le (norm_errOpLin_le hF hc1 hd h₀ h₁ h₂) w

end Bounds

/-- `√errConst ≤ √3 (15 A + 15 A₁/F + 4 A₂/F)` (the constant of `#1714`'s
`sqrt_negSob1_errOp_le`, times `√3` for the three components). -/
lemma sqrt_errConst_le {F A A₁ A₂ : ℝ} (hF : 0 < F) (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    √(errConst F A A₁ A₂) ≤ √3 * (15 * A + 15 * A₁ / F + 4 * A₂ / F) := by
  have p2 : 0 ≤ A₁ / F := div_nonneg hA₁ hF.le
  have p3 : 0 ≤ A₂ / F := div_nonneg hA₂ hF.le
  have hK : errConst F A A₁ A₂ ≤ 3 * (15 * A + 15 * A₁ / F + 4 * A₂ / F) ^ 2 := by
    have e1 : A₁ ^ 2 / F ^ 2 = (A₁ / F) ^ 2 := by rw [div_pow]
    have e2 : A₂ ^ 2 / F ^ 2 = (A₂ / F) ^ 2 := by rw [div_pow]
    rw [errConst, e1, e2, mul_div_assoc, mul_div_assoc]
    nlinarith [mul_nonneg hA p2, mul_nonneg hA p3, mul_nonneg p2 p3]
  have hS : 0 ≤ 15 * A + 15 * A₁ / F + 4 * A₂ / F := by positivity
  calc √(errConst F A A₁ A₂) ≤ √(3 * (15 * A + 15 * A₁ / F + 4 * A₂ / F) ^ 2) :=
        Real.sqrt_le_sqrt hK
    _ = √3 * (15 * A + 15 * A₁ / F + 4 * A₂ / F) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hS]

/-- **H-first on `L²`, split form** (`#1714`'s `sqrt_negSob1_errOp_le_split` for every `L²`
field): with `|c| ≤ A τ x R`, `|∂c| ≤ A₁ x`, `|d| ≤ A₂ x`,
`‖errOpL w‖ ≤ √3 (15 A τ x R + (15 A₁ + 4 A₂) x / F) ‖w‖`. -/
theorem norm_errOpL_le_split {F A A₁ A₂ τ x R : ℝ} (hF : 0 < F) (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hc1 : ∀ j i k, ContDiff ℝ 1 (c j i k)) (hd : ∀ j i, Continuous (d j i))
    (h₀ : ∀ j i k y, |c j i k y| ≤ A * (τ * x * R))
    (h₁ : ∀ j i k y, |dphi (c j i k) k y| ≤ A₁ * x) (h₂ : ∀ j i y, |d j i y| ≤ A₂ * x)
    (w : L2S) :
    ‖errOpL hF hc1 hd h₀ h₁ h₂ w‖ ≤
      √3 * (15 * A * τ * x * R + (15 * A₁ + 4 * A₂) * x / F) * ‖w‖ := by
  refine (norm_errOpL_le hF hc1 hd h₀ h₁ h₂ w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg w))
  refine (sqrt_errConst_le hF (by positivity) (by positivity) (by positivity)).trans
    (le_of_eq ?_)
  ring

/-- The H-first constant of `#1713`: `C₁ = √3 · max (15 A) (15 A₁ + 4 A₂)`. -/
def firstConst (A A₁ A₂ : ℝ) : ℝ := √3 * max (15 * A) (15 * A₁ + 4 * A₂)

/-- **W2 absorption**: for `1 ≤ F`, `x ≤ 1/R`, the split bound is `#1713`'s `HFirst` shape
`(C₁/R + C₁ τ x R)`, with `C₁ = firstConst A A₁ A₂`. -/
lemma split_le_first {F A A₁ A₂ τ x R : ℝ} (hF : 1 ≤ F) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hR : 0 < R) (hxR : x ≤ 1 / R) :
    √3 * (15 * A * τ * x * R + (15 * A₁ + 4 * A₂) * x / F) ≤
      firstConst A A₁ A₂ / R + firstConst A A₁ A₂ * τ * x * R := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hm1 : 15 * A ≤ max (15 * A) (15 * A₁ + 4 * A₂) := le_max_left _ _
  have hm2 : 15 * A₁ + 4 * A₂ ≤ max (15 * A) (15 * A₁ + 4 * A₂) := le_max_right _ _
  have hB : 0 ≤ 15 * A₁ + 4 * A₂ := by positivity
  have hxF : x / F ≤ 1 / R := (div_le_self hx hF).trans hxR
  have t1 : 15 * A * τ * x * R ≤ max (15 * A) (15 * A₁ + 4 * A₂) * τ * x * R := by
    have : 0 ≤ τ * x * R := by positivity
    nlinarith
  have t2 : (15 * A₁ + 4 * A₂) * x / F ≤ max (15 * A) (15 * A₁ + 4 * A₂) / R := by
    rw [mul_div_assoc, div_eq_mul_one_div (max _ _) R]
    exact mul_le_mul hm2 hxF (div_nonneg hx (by linarith)) (hB.trans hm2)
  unfold firstConst
  calc √3 * (15 * A * τ * x * R + (15 * A₁ + 4 * A₂) * x / F)
      ≤ √3 * (max (15 * A) (15 * A₁ + 4 * A₂) * τ * x * R +
          max (15 * A) (15 * A₁ + 4 * A₂) / R) := mul_le_mul_of_nonneg_left (add_le_add t1 t2) h3
    _ = _ := by ring

/-- **`#1713`'s `HFirst` for `L²` fields.** Per box `j`, `b1 j = ‖errOpL_j (w j)‖` (the
first-order freezing error of box `j` applied to `w j = φ_j u ∈ L²`, coefficients cut off to the
box), `Uj j = ‖w j‖²`. -/
theorem hFirst_of_errOpL {ι : Type*} {F A A₁ A₂ τ R : ℝ} (hF : 1 ≤ F) (hA : 0 ≤ A)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hR : 0 < R) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxR : ∀ j, x j ≤ 1 / R)
    (c : ι → Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (d : ι → Fin 3 → Fin 6 → E3 → ℝ)
    (hc1 : ∀ n j i k, ContDiff ℝ 1 (c n j i k)) (hd : ∀ n j i, Continuous (d n j i))
    (h₀ : ∀ n j i k y, |c n j i k y| ≤ A * (τ * x n * R))
    (h₁ : ∀ n j i k y, |dphi (c n j i k) k y| ≤ A₁ * x n)
    (h₂ : ∀ n j i y, |d n j i y| ≤ A₂ * x n) (w : ι → L2S) :
    ScatStarSolBound3D.HFirst (firstConst A A₁ A₂) τ R x (fun n => ‖w n‖ ^ 2)
      (fun n => ‖errOpL (by linarith : (0 : ℝ) < F) (hc1 n) (hd n) (h₀ n) (h₁ n) (h₂ n)
        (w n)‖) := by
  intro n
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (norm_errOpL_le_split (by linarith) hA hA₁ hA₂ hτ (hx n) hR.le (hc1 n) (hd n)
    (h₀ n) (h₁ n) (h₂ n) (w n)).trans (mul_le_mul_of_nonneg_right
      (split_le_first hF hA₁ hA₂ hτ (hx n) hR (hxR n)) (norm_nonneg _))

/-- **Zeroth order on `L²`** (H-zero, vector form, REVIEW_1714 W1): with `c = 0` and
`|d| ≤ A₂`, `‖errOpL w‖ ≤ (6 A₂ / F) ‖w‖`. -/
theorem norm_errOpL_zero_le {F A₂ : ℝ} (hF : 0 < F) (hA₂ : 0 ≤ A₂)
    (hd : ∀ j i, Continuous (d j i)) (h₂ : ∀ j i x, |d j i x| ≤ A₂) (w : L2S) :
    ‖errOpL (c := fun _ _ _ _ => 0) (A := 0) (A₁ := 0) hF (fun _ _ _ => contDiff_const) hd
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [dphi]) h₂ w‖ ≤ 6 * A₂ / F * ‖w‖ := by
  refine (norm_errOpL_le hF _ hd _ _ h₂ w).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_)
    (norm_nonneg w))
  rw [errConst, show 3 * (216 * ((0 : ℝ) ^ 2 + 0 ^ 2 / F ^ 2) + 12 * (A₂ ^ 2 / F ^ 2)) =
    (6 * A₂ / F) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **`#1713`'s `HZero` for `L²` fields.** Per box, `b0 j = ‖Z_j (v j)‖ + ‖Z'_j (w j)‖`: the
`∇φ_j ⌟ u` term (`|d| ≤ G/R`, acting on `v j = u` near box `j`, `‖v j‖² ≤ Nj j`) and the
`ι(∇ log ρ)(φ_j u)` term (`|d'| ≤ C_z x_j`, acting on `w j = φ_j u`, `‖w j‖² = Uj j`). The
constants become `6G` and `6 C_z`. -/
theorem hZero_of_errOpL {ι : Type*} {F G Cz R : ℝ} (hF : 0 < F) (hG : 0 ≤ G) (hCz : 0 ≤ Cz)
    (hR : 0 < R) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j)
    (d d' : ι → Fin 3 → Fin 6 → E3 → ℝ) (hd : ∀ n j i, Continuous (d n j i))
    (hd' : ∀ n j i, Continuous (d' n j i)) (h₂ : ∀ n j i y, |d n j i y| ≤ G / R)
    (h₂' : ∀ n j i y, |d' n j i y| ≤ Cz * x n) (v w : ι → L2S) (Nj : ι → ℝ)
    (hv : ∀ n, ‖v n‖ ^ 2 ≤ Nj n) :
    ScatStarSolBound3D.HZero (6 * G) (6 * Cz) R F x Nj (fun n => ‖w n‖ ^ 2)
      (fun n =>
        ‖errOpL (c := fun _ _ _ _ => 0) (A := 0) (A₁ := 0) hF (fun _ _ _ => contDiff_const)
          (hd n) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [dphi]) (h₂ n) (v n)‖ +
        ‖errOpL (c := fun _ _ _ _ => 0) (A := 0) (A₁ := 0) hF (fun _ _ _ => contDiff_const)
          (hd' n) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp [dphi]) (h₂' n) (w n)‖) := by
  intro n
  rw [Real.sqrt_sq (norm_nonneg (w n))]
  have hv' : ‖v n‖ ≤ √(Nj n) := by
    rw [← Real.sqrt_sq (norm_nonneg (v n))]; exact Real.sqrt_le_sqrt (hv n)
  have e1 := norm_errOpL_zero_le hF (by positivity) (hd n) (h₂ n) (v n)
  have e2 := norm_errOpL_zero_le hF (by have := hx n; positivity) (hd' n) (h₂' n) (w n)
  have k1 : 6 * (G / R) / F * ‖v n‖ ≤ 6 * G / (R * F) * √(Nj n) := by
    rw [show 6 * (G / R) / F = 6 * G / (R * F) by field_simp]
    exact mul_le_mul_of_nonneg_left hv' (by positivity)
  have k2 : 6 * (Cz * x n) / F * ‖w n‖ = 6 * Cz * x n / F * ‖w n‖ := by ring
  linarith

end ErrOp

/-! ## 5. Box norms with `W = ι → H⁻¹_F` (`#1713`'s `BoxNorms`, ruling 6.1) -/

open ScatStarSolBoxNorms3D in
/-- **`#1713`'s box norms with the `L²` divergence type**: fields `L²(ℝ³; Sym⁶)` (any cut-offs
`cut` and per-box `H¹_{F,j}` norms `h1`), divergences `W = ι → Hm1F F` (entry `j` lives in box
`j`'s chart), `cutW j = id`, `hm1 j g = ‖g j‖`. -/
def boxNormsL2 {ι : Type*} (F : ℝ) (cut : ι → L2S → L2S) (h1 : ι → L2S → ℝ)
    (h1_nonneg : ∀ j v, 0 ≤ h1 j v) : BoxNorms ι L2S (ι → Hm1F F) where
  cut := cut
  cutW _ g := g
  h1 := h1
  hm1 j g := ‖g j‖
  h1_nonneg := h1_nonneg
  hm1_nonneg _ _ := norm_nonneg _

/-- **`δ_F` on `L²`, box by box**: `deltaBox D u j = D j u`, with `D j = φ_j δ_F` in box `j`'s
chart (e.g. an `errOpL` with coefficients `φ_j c_true`). -/
def deltaBox {ι : Type*} {F : ℝ} (D : ι → L2S →L[ℂ] Hm1F F) (u : L2S) : ι → Hm1F F :=
  fun j => D j u

open ScatStarSolBoxNorms3D in
/-- **Ruling 6.1 on the nose**: `‖δ_F u‖²_{H⁻¹_box} = Σ_j ‖φ_j δ_F u‖²_{H⁻¹_{F,j}}`. -/
theorem hm1BoxSq_deltaBox {ι : Type*} {F : ℝ} (cut : ι → L2S → L2S) (h1 : ι → L2S → ℝ)
    (h1_nonneg : ∀ j v, 0 ≤ h1 j v) (D : ι → L2S →L[ℂ] Hm1F F) (u : L2S) :
    (boxNormsL2 F cut h1 h1_nonneg).hm1BoxSq (deltaBox D u) =
      ∑' j, ENNReal.ofReal ‖D j u‖ ^ 2 := rfl

open ScatStarSolBoxNorms3D in
/-- **`#1713`'s `div` field for `L²` fields.** If, as continuous maps on `L²`, the frozen
divergence of the cut field splits as `P j = D j − Z j − Fst j` (an identity that only has to be
checked on `C¹_c`, `eq_of_eq_on_C1c`), then `‖P j u‖ ≤ ‖φ_j δ_F u‖ + ‖Z j u‖ + ‖Fst j u‖`. -/
theorem div_of_split {ι : Type*} {F : ℝ} (cut : ι → L2S → L2S) (h1 : ι → L2S → ℝ)
    (h1_nonneg : ∀ j v, 0 ≤ h1 j v) (P D Z Fst : ι → L2S →L[ℂ] Hm1F F)
    (hsplit : ∀ j (s : C1c), P j (toL2 s) = D j (toL2 s) - Z j (toL2 s) - Fst j (toL2 s))
    (u : L2S) (j : ι) :
    ‖P j u‖ ≤ (boxNormsL2 F cut h1 h1_nonneg).hm1 j
        ((boxNormsL2 F cut h1 h1_nonneg).cutW j (deltaBox D u)) + ‖Z j u‖ + ‖Fst j u‖ := by
  have hP : P j = D j - Z j - Fst j := eq_of_eq_on_C1c fun s => by simp [hsplit j s]
  change ‖P j u‖ ≤ ‖D j u‖ + ‖Z j u‖ + ‖Fst j u‖
  rw [hP]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  calc ‖D j u - Z j u - Fst j u‖ ≤ ‖D j u - Z j u‖ + ‖Fst j u‖ := norm_sub_le _ _
    _ ≤ ‖D j u‖ + ‖Z j u‖ + ‖Fst j u‖ := by linarith [norm_sub_le (D j u) (Z j u)]

/-! ## 6. The frozen divergence `δ_j` on `L²`, smooth fields, and cut-offs

`frozenDivL` is `δ_j` on every `L²` field, as the Fourier multiplier `ŵ ↦ δ̂_j ŵ` into `Hm1F`; its
norm squared is exactly `#1714`'s `divNegSq` (H3's `‖δ_j w‖²_{H⁻¹_F}`), so the `hj` of `froz` and
of `div` are one number (REVIEW_1714 W5). On smooth compactly supported fields it is
`toHm1 (divScatCurvedOp …)` (`frozenDivL_smooth`, through `#1714`'s Schwartz identification). -/

section Frozen

open FrozenHodgeGrad3D (Admissible divHat divNegSq fourierS6 divHat_upper continuous_divHat
  integrable_divNeg compS fourier_compS divHat_apply)
open ScatteringTensorFrozenOp3D (divScatCurvedOp fourier_divScatCurvedOp)
open GaugePenaltyLocalization3D (isBoxFn_divScatCurvedOp)

variable {K F a₁ a₂ b : ℝ}

lemma ae_hm1 {p : E3 → Prop} (h : ∀ᵐ ν ∂volume, p ν) : ∀ᵐ ν ∂hm1Meas F, p ν :=
  (withDensity_absolutelyContinuous volume (hm1Wt F)).ae_le h

lemma aesm_divHat (F a₁ a₂ b : ℝ) (w : L2S) :
    AEStronglyMeasurable (fun ν => divHat F a₁ a₂ b ν (fourierS6 w ν)) volume :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((continuous_divHat F a₁ a₂ b).aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable (fourierS6 w)))

lemma memLp_divHat (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    MemLp (fun ν => divHat F a₁ a₂ b ν (fourierS6 w ν)) 2 (hm1Meas F) := by
  refine (memLp_two_iff_integrable_sq_norm ((aesm_divHat F a₁ a₂ b w).mono_ac
    (withDensity_absolutelyContinuous _ _))).2 ?_
  have hw : hm1Wt F = fun ν => ((Real.toNNReal (1 / zetaSq F ν) : NNReal) : ℝ≥0∞) := rfl
  change Integrable _ (volume.withDensity (hm1Wt F))
  rw [hw, integrable_withDensity_iff_integrable_smul
    ((continuous_zetaSq F).measurable.const_div 1).real_toNNReal]
  refine (integrable_divNeg hp w).congr (.of_forall fun ν => ?_)
  have hz := zetaSq_pos hp.F_pos ν
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]
  ring

/-- `δ_j` on `L²`, as a linear map into `Hm1F`. -/
def frozenDivLin (hp : Admissible K F a₁ a₂ b) : L2S →ₗ[ℂ] Hm1F F where
  toFun w := (memLp_divHat hp w).toLp _
  map_add' w v := by
    refine Lp.ext ?_
    have hadd : (fourierS6 (w + v) : E3 → S6) =ᵐ[volume] fourierS6 w + fourierS6 v := by
      rw [map_add]; exact Lp.coeFn_add _ _
    filter_upwards [(memLp_divHat hp (w + v)).coeFn_toLp, (memLp_divHat hp w).coeFn_toLp,
      (memLp_divHat hp v).coeFn_toLp, Lp.coeFn_add ((memLp_divHat hp w).toLp _)
        ((memLp_divHat hp v).toLp _), ae_hm1 hadd] with ν h1 h2 h3 h4 h5
    rw [h4, h1, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
  map_smul' a w := by
    refine Lp.ext ?_
    have hsm : (fourierS6 (a • w) : E3 → S6) =ᵐ[volume] a • fourierS6 w := by
      rw [map_smul]; exact Lp.coeFn_smul _ _
    filter_upwards [(memLp_divHat hp (a • w)).coeFn_toLp, (memLp_divHat hp w).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_divHat hp w).toLp _), ae_hm1 hsm] with ν h1 h2 h3 h4
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul]

/-- `‖δ_j w‖²_{Hm1F} = divNegSq w` for every `w ∈ L²`. -/
theorem norm_sq_frozenDivLin (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    ‖frozenDivLin hp w‖ ^ 2 = divNegSq F a₁ a₂ b w := by
  change ‖(memLp_divHat hp w).toLp _‖ ^ 2 = _
  rw [norm_sq_eq_integral_hm1,
    integral_congr_ae (((memLp_divHat hp w).coeFn_toLp).mono fun ν h => by rw [h]),
    integral_hm1Meas hp.F_pos, divNegSq]
  congr 1; ext ν; ring

lemma divNegSq_le (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    divNegSq F a₁ a₂ b w ≤ 3 * ‖w‖ ^ 2 := by
  rw [← fourierS6.norm_map, FrozenHodgeGrad3D.norm_sq_eq_integral, divNegSq,
    ← integral_const_mul]
  refine integral_mono (integrable_divNeg hp w)
    (((Lp.memLp _).integrable_norm_pow two_ne_zero).const_mul 3) fun ν => ?_
  have hz := zetaSq_pos hp.F_pos ν
  rw [div_le_iff₀ hz]
  have := divHat_upper hp ν (fourierS6 w ν)
  linarith

/-- **`δ_j` on `L²`** (frozen, box `j`'s parameters), `‖δ_j w‖ ≤ √3 ‖w‖`. -/
def frozenDivL (hp : Admissible K F a₁ a₂ b) : L2S →L[ℂ] Hm1F F :=
  (frozenDivLin hp).mkContinuous √3 fun w => by
    rw [← Real.sqrt_sq (norm_nonneg (frozenDivLin hp w)), norm_sq_frozenDivLin,
      ← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (divNegSq_le hp w)

/-- **W5 on `L²`**: `‖δ_j w‖_{Hm1F} = √divNegSq w`, the `hj` of H3. -/
theorem norm_frozenDivL (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    ‖frozenDivL hp w‖ = √(divNegSq F a₁ a₂ b w) := by
  rw [← norm_sq_frozenDivLin hp w, Real.sqrt_sq (norm_nonneg _)]; rfl

/-- A smooth compactly supported field as an element of `C¹_c`. -/
def smoothC1c (g : E3 → S6) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) : C1c :=
  ⟨fun i x => (g x).ofLp i, mem_C1c.2 fun i =>
    ⟨((EuclideanSpace.proj i : S6 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (hgd.of_le (by norm_cast)),
     hgc.comp_left (g := fun y : S6 => y.ofLp i) (by simp)⟩⟩

lemma toL2_smoothC1c (g : E3 → S6) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    toL2 (smoothC1c g hgc hgd) = (hgd.continuous.memLp_of_hasCompactSupport hgc).toLp g :=
  Lp.ext ((toL2_ae _).trans ((Filter.EventuallyEq.of_eq rfl).trans
    (MemLp.coeFn_toLp _).symm))

omit [CompleteSpace G] in
/-- **Density for identities, smooth class**: continuous linear maps that agree on smooth
compactly supported fields are equal. -/
theorem eq_of_eq_on_smooth {P Q : L2S →L[ℂ] G}
    (h : ∀ (g : E3 → S6) (hgc : HasCompactSupport g) (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g),
      P (toL2 (smoothC1c g hgc hgd)) = Q (toL2 (smoothC1c g hgc hgd))) : P = Q := by
  have hD := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E3) (F := S6)
    (μ := volume) (p := 2) ENNReal.ofNat_ne_top
  have hS : {f : L2S | ∃ g : E3 → S6, f =ᵐ[volume] g ∧ HasCompactSupport g ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g} ⊆ {x | P x = Q x} := by
    rintro f ⟨g, hfg, hgc, hgd⟩
    have hf : f = toL2 (smoothC1c g hgc hgd) := by
      rw [toL2_smoothC1c]; exact Lp.ext (hfg.trans (MemLp.coeFn_toLp _).symm)
    simp only [Set.mem_ofPred_eq, hf, h g hgc hgd]
  refine ContinuousLinearMap.ext fun w => ?_
  exact (isClosed_eq P.continuous Q.continuous).closure_subset_iff.2 hS
    (hD.closure_eq ▸ Set.mem_univ w)

lemma l12_divScatCurvedOp (F a₁ a₂ b : ℝ) (u : C1c) :
    L12 (divScatCurvedOp F a₁ a₂ b u) :=
  L12.of_isBoxFn fun l => isBoxFn_divScatCurvedOp F a₁ a₂ b (fun i => (u.2 i).1)
    (fun i => (u.2 i).2) l

/-- **`δ_j` on smooth fields is the physical frozen divergence**: for `g` smooth compactly
supported, `frozenDivL (g) = toHm1 (divScatCurvedOp g)` (the identity the `div` split of
`div_of_split` is checked against). -/
theorem frozenDivL_smooth (hp : Admissible K F a₁ a₂ b) (g : E3 → S6)
    (hgc : HasCompactSupport g) (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    frozenDivL hp (toL2 (smoothC1c g hgc hgd)) =
      toHm1 hp.F_pos (divScatCurvedOp F a₁ a₂ b (smoothC1c g hgc hgd))
        (l12_divScatCurvedOp F a₁ a₂ b _) := by
  set u := hgc.toSchwartzMap hgd
  have hL : toL2 (smoothC1c g hgc hgd) = u.toLp 2 := by
    rw [toL2_smoothC1c]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (u.coeFn_toLp 2 (μ := volume)).symm)
  have h1 : (fourierS6 (u.toLp 2) : E3 → S6) =ᵐ[volume]
      ((𝓕 u : SchwartzMap E3 S6) : E3 → S6) := by
    have e : fourierS6 (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
    rw [e]
    exact (𝓕 u).coeFn_toLp 2
  have hcomp : (divScatCurvedOp F a₁ a₂ b (smoothC1c g hgc hgd)) =
      divScatCurvedOp F a₁ a₂ b (fun i => (compS u i : E3 → ℂ)) := rfl
  refine Lp.ext ?_
  change ((memLp_divHat hp _).toLp _ : E3 → V3) =ᵐ[hm1Meas F] _
  filter_upwards [(memLp_divHat hp (toL2 (smoothC1c g hgc hgd))).coeFn_toLp,
    toHm1_ae hp.F_pos (l12_divScatCurvedOp F a₁ a₂ b (smoothC1c g hgc hgd)), ae_hm1 h1]
    with ν e1 e2 e3
  rw [e1, e2, hL, e3]
  ext l
  simp only [fourierVec, hcomp]
  rw [fourier_divScatCurvedOp F a₁ a₂ b (fun i => compS u i) l ν, divHat_apply]
  simp only [fourier_compS, SchwartzMap.fourier_coe]

open ScatStarSolBoxNorms3D in
/-- **`#1713`'s `div` field for `L²` fields, split checked on smooth fields.** As `div_of_split`,
with the identity `P j = D j − Z j − Fst j` only required on smooth compactly supported fields
(where `frozenDivL_smooth`, `errOpL_toL2` and `cutL_toL2` evaluate every term). -/
theorem div_of_split_smooth {ι : Type*} (cut : ι → L2S → L2S) (h1 : ι → L2S → ℝ)
    (h1_nonneg : ∀ j v, 0 ≤ h1 j v) (P D Z Fst : ι → L2S →L[ℂ] Hm1F F)
    (hsplit : ∀ j (g : E3 → S6) (hgc : HasCompactSupport g)
      (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g),
      P j (toL2 (smoothC1c g hgc hgd)) = D j (toL2 (smoothC1c g hgc hgd)) -
        Z j (toL2 (smoothC1c g hgc hgd)) - Fst j (toL2 (smoothC1c g hgc hgd)))
    (u : L2S) (j : ι) :
    ‖P j u‖ ≤ (boxNormsL2 F cut h1 h1_nonneg).hm1 j
        ((boxNormsL2 F cut h1 h1_nonneg).cutW j (deltaBox D u)) + ‖Z j u‖ + ‖Fst j u‖ := by
  have hP : P j = D j - Z j - Fst j := eq_of_eq_on_smooth fun g hgc hgd => by
    simp [hsplit j g hgc hgd]
  change ‖P j u‖ ≤ ‖D j u‖ + ‖Z j u‖ + ‖Fst j u‖
  rw [hP]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  calc ‖D j u - Z j u - Fst j u‖ ≤ ‖D j u - Z j u‖ + ‖Fst j u‖ := norm_sub_le _ _
    _ ≤ ‖D j u‖ + ‖Z j u‖ + ‖Fst j u‖ := by linarith [norm_sub_le (D j u) (Z j u)]

end Frozen

/-- **Cut-off on `L²`**: multiplication by a `C¹` function `φ` with `|φ| ≤ M`, extended from
`C¹_c` (where it is `u ↦ φ u`), with `‖φ w‖ ≤ M ‖w‖`. -/
def cutLin (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) : C1c →ₗ[ℂ] C1c where
  toFun u := ⟨fun i x => (φ x : ℂ) * (u : Fin 6 → E3 → ℂ) i x, mem_C1c.2 fun i =>
    ⟨(Complex.ofRealCLM.contDiff.comp hφ).mul (u.2 i).1, (u.2 i).2.mul_left⟩⟩
  map_add' u v := by ext i x; simp [mul_add]
  map_smul' a u := by ext i x; simp; ring

lemma norm_toL2_cutLin_le (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (u : C1c) : ‖toL2 (cutLin φ hφ u)‖ ≤ M * ‖toL2 u‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsq : ‖toL2 (cutLin φ hφ u)‖ ^ 2 ≤ M ^ 2 * ‖toL2 u‖ ^ 2 := by
    rw [norm_sq_toL2, norm_sq_toL2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul]
    have hi : ∀ (v : C1c), Integrable fun x => ‖(v : Fin 6 → E3 → ℂ) i x‖ ^ 2 := fun v =>
      ((v.2 i).1.continuous.memLp_of_hasCompactSupport (v.2 i).2).integrable_norm_pow
        two_ne_zero
    refine integral_mono (hi _) ((hi u).const_mul _) fun x => ?_
    change ‖(φ x : ℂ) * (u : Fin 6 → E3 → ℂ) i x‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
      (sq_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg (toL2 (cutLin φ hφ u))),
    ← Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg (toL2 u))), mul_pow]
  exact Real.sqrt_le_sqrt hsq

/-- **`φ ·` on `L²`.** -/
def cutL (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) {M : ℝ} (_hM : ∀ x, |φ x| ≤ M) : L2S →L[ℂ] L2S :=
  extendL (toL2 ∘ₗ cutLin φ hφ)

theorem cutL_toL2 (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (u : C1c) : cutL φ hφ hM (toL2 u) = toL2 (cutLin φ hφ u) :=
  extendL_toL2 (T := toL2 ∘ₗ cutLin φ hφ) (norm_toL2_cutLin_le φ hφ hM) u

theorem norm_cutL_le (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (w : L2S) : ‖cutL φ hφ hM w‖ ≤ M * ‖w‖ :=
  norm_extendL_le (T := toL2 ∘ₗ cutLin φ hφ) (norm_toL2_cutLin_le φ hφ hM) w

/-! ## 7. Controls -/

omit [CompleteSpace G] in
/-- **Control**: the extension is not automatic. The bound `‖T s‖ ≤ C ‖s‖` on `C¹_c` is what makes
`extendL` agree with `T`; for `C < 0` the hypothesis already forces `T = 0` on `C¹_c`, so the
statement cannot be fed a negative constant to manufacture a nonzero operator. -/
theorem extendL_bound_forces_zero {T : C1c →ₗ[ℂ] G} {C : ℝ} (hC : C < 0)
    (hT : ∀ s, ‖T s‖ ≤ C * ‖toL2 s‖) (s : C1c) : T s = 0 := by
  have h := hT s
  have : C * ‖toL2 s‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le (norm_nonneg _)
  exact norm_le_zero_iff.mp (h.trans this)

end MathlibExt.Analysis.Scattering.DivL2Extension3D
