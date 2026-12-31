/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cut-transform identities in a normal gauge (W6f′, identities I1–I5)

On a `ScatChart` whose frame is in the normal gauge of the boundary defining function `x`
(`NormalGauge`: `V₀ x = x²`, `V_j x = 0`, `Γ^k_00 = 0`, `Γ⁰_0j = Γ⁰_j0 = 0`, `Γ⁰_00 = 2x`, the
frame bracket `[V₀, V_j] = x V_j` and the matching torsion-free relation of `Γ`, for tangential
`j, k ∈ {1, 2}`), the conjugated symmetric gradient of a tangential one-form splits into its
tangential block and an `e₀ ⊙ ·` part, and the ray transform `BF` of a geodesic family turns the
`e₀ ⊙ d_Y h` part of a scalar into explicit zeroth-order terms. Nothing here assumes that the
level surfaces of `x` are umbilic: the shape-operator term `𝒮_{jk} = Γ^k_{j0}` is kept whole.

## Main results

* `unsym_dsF_tangential` (I1): for tangential `v`,
  `dsF F v = d^s_Y v + e₀ ⊙ m_F v` with `(m_F v)_j = ½(V₀ - F) v_j - Σ_k Γs^k_{0j} v_k`.
* `mF_dY` (I2): `m_F (d_Y w) = ½ d_Y((V₀ - F) w) - 𝒮 d_Y w`, `𝒮_{jk} = Γ^k_{j0}`; the two
  `x`-terms (from the bracket and from torsion) cancel exactly.
* `BF_e0dY` (I3): `BF (e₀ ⊙ d_Y h) = BF (Σ_F h)`,
  `Σ_F h = -2 (V₀ - F - 2x) h e₀e₀ + 2 h Γ⁰_tan` (a weighted integration by parts along the curve).
* `BF_dsYdY` (I4): `BF (d^s_Y d_Y w) = -½ BF (Σ_F ((V₀ - F) w)) + BF (e₀ ⊙ 𝒮 d_Y w)`.
* `launch_congr` (I5): every launch-point operator that reads the transform only at its own base
  point (the `normalFnW` of `KernelToBox3D` with any launch weight `W z λ θ` is one) inherits
  (I0)–(I4); `control_time_weight`: with a weight inside the `t`-integral the gauge identity fails.

`BF_dsF_eq_zero_C1` is `BF_dsF_eq_zero` for a `C¹` one-form (the frame is only `C²`, so `d_Y w`
is not a test field in the `C^∞` sense of `IsTestField`).

No mathematical novelty is claimed. The identities are those of P. Stefanov, G. Uhlmann,
A. Vasy, *Local and global boundary rigidity and the geodesic X-ray transform in the normal gauge*,
Ann. of Math. 194 (2021), arXiv:1702.03638 (§3, the normal-gauge reduction), written out in the
objects of `ScatTensorDefs3D`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalGaugeIdentities3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-! ## Symmetric-tensor bookkeeping -/

/-- `toSym6` inverts `unsym`. -/
theorem toSym6_unsym (u : Sym6) : toSym6 (unsym u) = u := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  ext k
  fin_cases k <;> simp [toSym6, unsym, symIdx, symCoef, mul_div_cancel₀ _ h2]

/-- `toSym6` is additive. -/
theorem toSym6_add (S T : Fin 3 → Fin 3 → ℂ) : toSym6 (S + T) = toSym6 S + toSym6 T := by
  ext k; simp [toSym6, mul_add]

/-- `unsym` commutes with scalars. -/
theorem unsym_smul (c : ℂ) (u : Sym6) (i j : Fin 3) : unsym (c • u) i j = c * unsym u i j := by
  fin_cases i <;> fin_cases j <;> simp [unsym, mul_div_assoc]

/-- The tangential block of a matrix (entries with an index `0` set to `0`). -/
def tanPart (T : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℂ := if i = 0 ∨ j = 0 then 0 else T i j

/-- `e₀ ⊙ m`: the symmetric matrix with `(0, j) = (j, 0) = m_j` for `j ≠ 0` and `0` elsewhere. -/
def e0odot (m : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  if i = 0 then (if j = 0 then 0 else m j) else (if j = 0 then m i else 0)

lemma tanPart_symm {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) (i j : Fin 3) :
    tanPart T i j = tanPart T j i := by
  unfold tanPart; rw [hT i j]; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

lemma e0odot_symm (m : Fin 3 → ℂ) (i j : Fin 3) : e0odot m i j = e0odot m j i := by
  unfold e0odot; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-! ## The normal gauge -/

variable (ch : ScatChart)

/-- The frame derivative `V_i h` of a scalar. -/
def Vd (h : E3 → ℂ) (i : Fin 3) (z : E3) : ℂ := fderiv ℝ h z (ch.frame z i)

/-- The normal gauge of a scattering chart: the frame is `(x² ∂_x̃, x ∂_{y₁}, x ∂_{y₂})` in the
normal coordinates `(x̃, y)` of a metric `g = dx̃² + h`, `x = x̃ + c`. Stated as data on the chart:
for tangential `j, k ∈ {1, 2}` and `z` in the region, `V₀ x = x²`, `V_j x = 0`, `Γ^k_00 = 0`,
`Γ⁰_0j = Γ⁰_j0 = 0`, `Γ⁰_00 = 2x`, the bracket `[V₀, V_j] = x V_j`, and the torsion-free relation
`Γ^k_0j - Γ^k_j0 = x δ_jk` (the tangential components of `∇_{V₀}V_j - ∇_{V_j}V₀ = [V₀, V_j]`).
The instance is owned by the chart (the `E₁` normal coordinates of the level `S_τ`). -/
structure NormalGauge : Prop where
  Vx0 : ∀ z ∈ ch.region, fderiv ℝ ch.x z (ch.frame z 0) = ch.x z ^ 2
  Vxj : ∀ z ∈ ch.region, ∀ j, j ≠ 0 → fderiv ℝ ch.x z (ch.frame z j) = 0
  Γk00 : ∀ z ∈ ch.region, ∀ k, k ≠ 0 → ch.Γ z k 0 0 = 0
  Γ00j : ∀ z ∈ ch.region, ∀ j, j ≠ 0 → ch.Γ z 0 0 j = 0
  Γ0j0 : ∀ z ∈ ch.region, ∀ j, j ≠ 0 → ch.Γ z 0 j 0 = 0
  Γ000 : ∀ z ∈ ch.region, ch.Γ z 0 0 0 = 2 * ch.x z
  bracket : ∀ z ∈ ch.region, ∀ j, j ≠ 0 →
    fderiv ℝ (fun y => ch.frame y j) z (ch.frame z 0) -
      fderiv ℝ (fun y => ch.frame y 0) z (ch.frame z j) = ch.x z • ch.frame z j
  torsion : ∀ z ∈ ch.region, ∀ j k, j ≠ 0 → k ≠ 0 →
    ch.Γ z k 0 j - ch.Γ z k j 0 = if j = k then ch.x z else 0

/-- A tangential one-form: its `e₀` component vanishes. -/
def IsTangential (v : E3 → Vec3C) : Prop := ∀ z, v z 0 = 0

/-- `(m_F v)_j = ½ (V₀ v_j - F v_j) - Σ_k Γs^k_{0j} v_k`. -/
def mF (F : ℝ) (v : E3 → Vec3C) (z : E3) (j : Fin 3) : ℂ :=
  (ch.frameD v z 0 j - F * v z j) / 2 - ∑ k, (ch.Γs z k 0 j : ℂ) * v z k

/-- The shape-operator matrix `𝒮_{jk} = Γ^k_{j0}` (`x²` times the shape operator of the levels of
`x̃`; it vanishes on the model chart). -/
def shapeOp (z : E3) (j k : Fin 3) : ℝ := ch.Γ z k j 0

/-- The tangential gradient `d_Y w = (0, V₁ w, V₂ w)` of a scalar. -/
def dY (w : E3 → ℂ) (z : E3) : Vec3C :=
  WithLp.toLp 2 fun j => if j = 0 then 0 else Vd ch w j z

/-- `𝒮 d_Y w`, as a vector `(0, (𝒮 d_Y w)_1, (𝒮 d_Y w)_2)`. -/
def shapeDY (w : E3 → ℂ) (z : E3) (j : Fin 3) : ℂ :=
  if j = 0 then 0 else ∑ k, (shapeOp ch z j k : ℂ) * dY ch w z k

/-! ## The conjugation weight -/

/-- The conjugation weight `e^{F/x}`, as a complex function. -/
def ex (F : ℝ) (y : E3) : ℂ := ((rexp (F / ch.x y) : ℝ) : ℂ)

lemma differentiableAt_x {z : E3} (hz : z ∈ ch.region) : DifferentiableAt ℝ ch.x z :=
  (ch.contDiffOn_x.differentiableOn (by norm_num)).differentiableAt
    (ch.isOpen_region.mem_nhds hz)

lemma hasFDerivAt_ex (F : ℝ) {z : E3} (hz : z ∈ ch.region) :
    HasFDerivAt (ex ch F) ((Complex.ofRealCLM.comp
      ((rexp (F / ch.x z) * (-F / ch.x z ^ 2)) • fderiv ℝ ch.x z))) z := by
  have hx := (differentiableAt_x ch hz).hasFDerivAt
  have hx0 : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  have h1 : HasFDerivAt (fun y => F / ch.x y) ((-F / ch.x z ^ 2) • fderiv ℝ ch.x z) z := by
    have := HasFDerivAt.const_mul ((hasFDerivAt_inv hx0).comp z hx) F
    convert this using 1
    · ext y; simp [div_eq_mul_inv]
    · ext d; simp [div_eq_mul_inv]; ring
  have h2 := HasFDerivAt.exp h1
  have h3 := (Complex.ofRealCLM.hasFDerivAt (x := rexp (F / ch.x z))).comp z h2
  rw [show ex ch F = ⇑Complex.ofRealCLM ∘ fun x => rexp (F / ch.x x) from rfl, ← smul_smul]
  exact h3

lemma fderiv_ex (F : ℝ) {z : E3} (hz : z ∈ ch.region) (d : E3) :
    fderiv ℝ (ex ch F) z d =
      ex ch F z * ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z d : ℝ) : ℂ) := by
  rw [(hasFDerivAt_ex ch F hz).fderiv]
  simp [ex]; ring

lemma ex_ne_zero (F : ℝ) (z : E3) : ex ch F z ≠ 0 := by
  simp [ex]

lemma ex_mul_inv (F : ℝ) (z : E3) :
    ((rexp (-F / ch.x z) : ℝ) : ℂ) * ex ch F z = 1 := by
  rw [ex, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num [neg_div]

/-! ## (I1) The normal-gauge split -/

/-- The derivative of a conjugated component along a frame vector. -/
lemma frameD_conj (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    {k : Fin 3} (hv : DifferentiableAt ℝ (fun y => v y k) z) (i : Fin 3) :
    ch.frameD (fun y => ex ch F y • v y) z i k =
      ex ch F z * ch.frameD v z i k + v z k * fderiv ℝ (ex ch F) z (ch.frame z i) := by
  have he : DifferentiableAt ℝ (ex ch F) z := (hasFDerivAt_ex ch F hz).differentiableAt
  simp only [ScatChart.frameD]
  have : (fun y => (ex ch F y • v y) k) = (ex ch F) * fun y => v y k := by
    funext y; simp
  rw [this, fderiv_mul he hv]
  simp [smul_eq_mul]

/-- (I1a, any chart) `dsF v = d^s v + (v_j ℓ_i + v_i ℓ_j)/2`, `ℓ_i = -F V_i x / x²`. -/
lemma unsym_dsF_eq (F : ℝ) {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hv : ∀ k, DifferentiableAt ℝ (fun y => v y k) z) (i j : Fin 3) :
    unsym (ch.dsF F v z) i j = ch.dsym v z i j +
      (v z j * ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z i) : ℝ) : ℂ) +
        v z i * ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z j) : ℝ) : ℂ)) / 2 := by
  have hsym := ch.dsym_symm (fun y => ex ch F y • v y) z
  simp only [ScatChart.dsF]
  rw [unsym_smul]
  change ((rexp (-F / ch.x z) : ℝ) : ℂ) *
    unsym (toSym6 (ch.dsym (fun y => ex ch F y • v y) z)) i j = _
  rw [unsym_toSym6 hsym]
  simp only [ScatChart.dsym, frameD_conj ch F hz (hv _), fderiv_ex ch F hz, PiLp.smul_apply,
    smul_eq_mul]
  have hinv := ex_mul_inv ch F z
  set e := ex ch F z
  set c : ℂ := ((rexp (-F / ch.x z) : ℝ) : ℂ)
  have hsum : ∑ k, (ch.Γs z k i j : ℂ) * (e * v z k) = e * ∑ k, (ch.Γs z k i j : ℂ) * v z k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  linear_combination ((ch.frameD v z i j + ch.frameD v z j i) / 2 -
    ∑ k, (ch.Γs z k i j : ℂ) * v z k +
    (v z j * ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z i) : ℝ) : ℂ) +
        v z i * ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z j) : ℝ) : ℂ)) / 2) * hinv

variable {ch}

/-- **(I1) The normal-gauge split.** For a tangential one-form `v` (differentiable at `z`),
`dsF F v = d^s_Y v + e₀ ⊙ m_F v`: the `(00)` entry vanishes (`Γ^k_00 = 0`), the tangential block is
unconjugated (`V_j x = 0`), and the mixed entries are `m_F v` (`V₀ (F/x) = -F`). -/
theorem unsym_dsF_tangential (hng : NormalGauge ch) (F : ℝ) {v : E3 → Vec3C}
    (htan : IsTangential v) {z : E3} (hz : z ∈ ch.region)
    (hv : ∀ k, DifferentiableAt ℝ (fun y => v y k) z) (i j : Fin 3) :
    unsym (ch.dsF F v z) i j = tanPart (ch.dsym v z) i j + e0odot (mF ch F v z) i j := by
  rw [unsym_dsF_eq ch F hz hv]
  have hv0 : (fun y => v y 0) = fun _ => 0 := funext htan
  have hD0 : ∀ i, ch.frameD v z i 0 = 0 := fun i => by
    simp [ScatChart.frameD, hv0]
  have hx0 : ch.x z ≠ 0 := (ch.x_pos z hz).ne'
  have h0 : ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z 0) : ℝ) : ℂ) = -F := by
    rw [hng.Vx0 z hz, show -F / ch.x z ^ 2 * ch.x z ^ 2 = -F by field_simp]; push_cast; ring
  have hj : ∀ j, j ≠ 0 → ((-F / ch.x z ^ 2 * fderiv ℝ ch.x z (ch.frame z j) : ℝ) : ℂ) = 0 :=
    fun j hj => by rw [hng.Vxj z hz j hj]; simp
  have hΓ1 := hng.Γk00 z hz 1 (by decide)
  have hΓ2 := hng.Γk00 z hz 2 (by decide)
  have hvz := htan z
  fin_cases i <;> fin_cases j <;>
    simp [tanPart, e0odot, ScatChart.dsym, ScatChart.Γs, Fin.sum_univ_three,
      hD0, h0, hj, hΓ1, hΓ2, hvz, mF] <;> ring

/-! ## (I2) The split on tangential gradients -/

/-- The derivative of `V_i w` (product rule for `y ↦ Dw(y) (V_i y)`). -/
lemma fderiv_Vd {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (z : E3) (i : Fin 3) (d : E3) :
    fderiv ℝ (Vd ch w i) z d = fderiv ℝ (fderiv ℝ w) z d (ch.frame z i) +
      fderiv ℝ w z (fderiv ℝ (fun y => ch.frame y i) z d) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ w) z :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have hu : DifferentiableAt ℝ (fun y => ch.frame y i) z :=
    ((ch.contDiff_frame i).differentiable (by norm_num)) z
  rw [show Vd ch w i = fun y => fderiv ℝ w y (ch.frame y i) from rfl, fderiv_clm_apply hc hu]
  simp [add_comm]

/-- The frame bracket on scalars: `V₀ V_j w = V_j V₀ w + x V_j w` (symmetry of the second
derivative of a `C²` scalar and `[V₀, V_j] = x V_j`). -/
lemma frame_comm (hng : NormalGauge ch) {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {z : E3}
    (hz : z ∈ ch.region) {j : Fin 3} (hj : j ≠ 0) :
    fderiv ℝ (Vd ch w j) z (ch.frame z 0) =
      fderiv ℝ (Vd ch w 0) z (ch.frame z j) + (ch.x z : ℂ) * Vd ch w j z := by
  have hsym := ContDiffAt.isSymmSndFDerivAt (hw.contDiffAt (x := z)) (by simp)
  have hb := hng.bracket z hz j hj
  rw [sub_eq_iff_eq_add] at hb
  rw [fderiv_Vd hw, fderiv_Vd hw, hb, map_add, map_smul, Complex.real_smul,
    hsym (ch.frame z 0) (ch.frame z j)]
  simp only [Vd]
  ring

/-- **(I2) The split on gradients.** `m_F (d_Y w) = ½ d_Y((V₀ - F) w) - 𝒮 d_Y w`: the `x`-term of
the bracket and the `x`-term of torsion cancel exactly, so only `𝒮_{jk} = Γ^k_{j0}` survives. -/
theorem mF_dY (hng : NormalGauge ch) (F : ℝ) {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {z : E3}
    (hz : z ∈ ch.region) {j : Fin 3} (hj : j ≠ 0) :
    mF ch F (dY ch w) z j =
      Vd ch (fun y => Vd ch w 0 y - F * w y) j z / 2 - shapeDY ch w z j := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hV0 : DifferentiableAt ℝ (Vd ch w 0) z := by
    have := (hw.fderiv_right (m := 1) (by norm_num)).clm_apply
      ((ch.contDiff_frame 0).of_le (by norm_num))
    exact (this.differentiable (by norm_num)) z
  have hsub : Vd ch (fun y => Vd ch w 0 y - F * w y) j z =
      fderiv ℝ (Vd ch w 0) z (ch.frame z j) - F * Vd ch w j z := by
    change fderiv ℝ (fun y => Vd ch w 0 y - (F : ℂ) * w y) z (ch.frame z j) = _
    rw [fderiv_fun_sub hV0 ((hw1 z).const_mul _), fderiv_const_mul (hw1 z)]
    simp [Vd]
  have hdYj : (fun y => (dY ch w y) j) = Vd ch w j := by
    funext y; simp [dY, hj]
  have hD : ch.frameD (dY ch w) z 0 j = fderiv ℝ (Vd ch w 0) z (ch.frame z j) +
      (ch.x z : ℂ) * Vd ch w j z := by
    simp only [ScatChart.frameD, hdYj]; exact frame_comm hng hw hz hj
  have hdY : ∀ k, (dY ch w z) k = if k = 0 then 0 else Vd ch w k z := fun k => by simp [dY]
  have ht1 := hng.torsion z hz j 1 hj (by decide)
  have ht2 := hng.torsion z hz j 2 hj (by decide)
  rw [hsub]
  simp only [mF, hD, shapeDY, hj, ite_false, shapeOp, ScatChart.Γs, Fin.sum_univ_three, hdY]
  have e1 : ch.Γ z 1 0 j = ch.Γ z 1 j 0 + (if j = 1 then ch.x z else 0) := by linarith
  have e2 : ch.Γ z 2 0 j = ch.Γ z 2 j 0 + (if j = 2 then ch.x z else 0) := by linarith
  rw [e1, e2]
  fin_cases j
  · exact absurd rfl hj
  all_goals simp; ring

/-! ## Integrability and the fundamental theorem of calculus along a curve -/

omit ch in
/-- A function continuous on an open set, vanishing off a closed subset of it, is continuous. -/
lemma continuous_of_continuousOn_closed {V : Type*} [TopologicalSpace V] [Zero V] {s C : Set E3}
    {f : E3 → V} (hf : ContinuousOn f s) (hs : IsOpen s) (hC : IsClosed C) (hCs : C ⊆ s)
    (hf0 : ∀ y ∉ C, f y = 0) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ s
  · exact hf.continuousAt (hs.mem_nhds hy)
  · have hyC : y ∉ C := fun h => hy (hCs h)
    have h0 : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hC.isOpen_compl.mem_nhds hyC] with y' hy' using hf0 y' hy'
    exact (continuousAt_const (y := (0 : V))).congr h0.symm

omit ch in
/-- `toSym6` commutes with scalars. -/
lemma toSym6_smul (c : ℂ) (T : Fin 3 → Fin 3 → ℂ) :
    toSym6 (fun i j => c * T i j) = c • toSym6 T := by
  ext k; simp [toSym6]; ring

omit ch in
lemma toSym6_zero : toSym6 (fun _ _ => 0) = 0 := by ext k; simp [toSym6]

omit ch in
lemma continuous_symPair : Continuous symPair := by
  unfold symPair toSym6
  fun_prop

omit ch in
/-- `toSym6` of a matrix continuous on a set is continuous on it. -/
lemma continuousOn_toSym6 {s : Set E3} {T : E3 → Fin 3 → Fin 3 → ℂ}
    (hT : ∀ i j, ContinuousOn (fun y => T y i j) s) : ContinuousOn (fun y => toSym6 (T y)) s := by
  unfold toSym6
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  exact continuousOn_const.mul (hT _ _)

omit ch in
/-- The fundamental theorem of calculus for a primitive that vanishes once the curve has left
`K` for good. -/
lemma integral_eq_zero_of_exit {γ : ℝ → E3} {K : Set E3} {T : ℝ}
    (hT : ∀ t, T < |t| → γ t ∉ K) {f f' : ℝ → ℂ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hf'c : Continuous f') (hf0 : ∀ t, γ t ∉ K → f t = 0) (hf'0 : ∀ t, γ t ∉ K → f' t = 0) :
    ∫ t, f' t = 0 := by
  have hcs : ∀ g : ℝ → ℂ, (∀ t, γ t ∉ K → g t = 0) → HasCompactSupport g :=
    fun g hg0 => HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => by
      refine hg0 t (hT t ?_)
      by_contra h
      exact ht (abs_le.1 (not_lt.1 h))
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hf'c.integrable_of_hasCompactSupport (hcs f' hf'0))
    (hfc.integrable_of_hasCompactSupport (hcs f hf0))

variable (fam : CurveFamily ch)

/-- The integrand of `BF`. -/
def bfI (F : ℝ) (u : E3 → Sym6) (z : E3) (lam θ t : ℝ) : ℂ :=
  ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
    ((rexp (F / ch.x (fam.γ z lam θ t) - F / ch.x z) : ℝ) : ℂ) *
    ⟪symPair (fam.vel z lam θ t), u (fam.γ z lam θ t)⟫_ℂ

lemma BF_eq_integral_bfI (F : ℝ) (u : E3 → Sym6) (z : E3) (lam θ : ℝ) :
    fam.BF F u z lam θ = ∫ t, bfI fam F u z lam θ t := rfl

lemma continuous_vel (hg : fam.IsGeodesic) (z : E3) (lam θ : ℝ) :
    Continuous (fam.vel z lam θ) :=
  continuous_iff_continuousAt.2 fun t => (hg z lam θ t).continuousAt

lemma continuous_γ (z : E3) (lam θ : ℝ) : Continuous (fam.γ z lam θ) :=
  continuous_iff_continuousAt.2 fun t => (fam.hasDerivAt_γ z lam θ t).continuousAt

/-- On the region, the `BF` weight is `e^{-F/x(z)} e^{F/x(γ t)}`. -/
lemma bfI_toSym6 (F : ℝ) (T : E3 → Fin 3 → Fin 3 → ℂ) {C : Set E3} (hCr : C ⊆ ch.region)
    (hT0 : ∀ y ∉ C, ∀ i j, T y i j = 0) (z : E3) (lam θ t : ℝ) :
    bfI fam F (fun y => toSym6 (T y)) z lam θ t = ((rexp (-F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (fam.vel z lam θ t),
        toSym6 (fun i j => ex ch F (fam.γ z lam θ t) * T (fam.γ z lam θ t) i j)⟫_ℂ := by
  unfold bfI
  set y := fam.γ z lam θ t
  by_cases hy : y ∈ ch.region
  · rw [indicator_of_mem hy, one_mul, toSym6_smul, inner_smul_right, ex,
      show F / ch.x y - F / ch.x z = -F / ch.x z + F / ch.x y by ring, Real.exp_add]
    push_cast; ring
  · have hyC : y ∉ C := fun h => hy (hCr h)
    have : (fun i j => ex ch F y * T y i j) = fun _ _ => 0 := by
      funext i j; simp [hT0 y hyC]
    rw [indicator_of_notMem hy, this, toSym6_zero, inner_zero_right]
    simp

/-- **Integrability of `BF`'s integrand** for a tensor continuous on the region and vanishing off
a closed subset `C` of it that the curve leaves for good. -/
lemma integrable_bfI (hg : fam.IsGeodesic) (F : ℝ) {T : E3 → Fin 3 → Fin 3 → ℂ}
    (hT : ∀ i j, ContinuousOn (fun y => T y i j) ch.region) {C : Set E3} (hC : IsClosed C)
    (hCr : C ⊆ ch.region) (hT0 : ∀ y ∉ C, ∀ i j, T y i j = 0) {z : E3} {lam θ : ℝ}
    (hexit : ∃ T₀, ∀ t, T₀ < |t| → fam.γ z lam θ t ∉ C) :
    Integrable (bfI fam F (fun y => toSym6 (T y)) z lam θ) := by
  obtain ⟨T₀, hT₀⟩ := hexit
  have hU : Continuous fun y => toSym6 (fun i j => ex ch F y * T y i j) := by
    refine continuous_of_continuousOn_closed (continuousOn_toSym6 fun i j => ?_)
      ch.isOpen_region hC hCr fun y hy => ?_
    · exact ((ch.contDiffOn_expC F).continuousOn).mul (hT i j)
    · have : (fun i j => ex ch F y * T y i j) = fun _ _ => 0 := by
        funext i j; simp [hT0 y hy]
      rw [this, toSym6_zero]
  have hG : Continuous fun t => ((rexp (-F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (fam.vel z lam θ t), toSym6 (fun i j =>
        ex ch F (fam.γ z lam θ t) * T (fam.γ z lam θ t) i j)⟫_ℂ :=
    continuous_const.mul ((continuous_symPair.comp (continuous_vel fam hg z lam θ)).inner
      (hU.comp (continuous_γ fam z lam θ)))
  have hcs : HasCompactSupport fun t => ((rexp (-F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (fam.vel z lam θ t), toSym6 (fun i j =>
        ex ch F (fam.γ z lam θ t) * T (fam.γ z lam θ t) i j)⟫_ℂ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -T₀) (b := T₀)) fun t ht => ?_
    have hout : fam.γ z lam θ t ∉ C := hT₀ t (by
      by_contra h; exact ht (abs_le.1 (not_lt.1 h)))
    have : (fun i j => ex ch F (fam.γ z lam θ t) * T (fam.γ z lam θ t) i j) = fun _ _ => 0 := by
      funext i j; simp [hT0 _ hout]
    rw [this, toSym6_zero, inner_zero_right, mul_zero]
  rw [show bfI fam F (fun y => toSym6 (T y)) z lam θ = _ from
    funext (bfI_toSym6 fam F T hCr hT0 z lam θ)]
  exact hG.integrable_of_hasCompactSupport hcs

/-! ## (I3) The scalar weighted integration by parts -/

variable (ch) in
/-- `e₀ ⊙ d_Y h` for a scalar `h`, as a matrix. -/
def e0dY (h : E3 → ℂ) (y : E3) : Fin 3 → Fin 3 → ℂ := e0odot (fun j => Vd ch h j y)

variable (ch) in
/-- `Σ_F h = -2 (V₀ - F - 2x) h e₀e₀ + 2 h Γ⁰_tan`, as a matrix (`Γ⁰_tan` the symmetrised
tangential block of `Γ⁰`, the bend). -/
def SigmaF (F : ℝ) (h : E3 → ℂ) (y : E3) (i j : Fin 3) : ℂ :=
  if i = 0 ∧ j = 0 then -2 * (Vd ch h 0 y - F * h y - 2 * ch.x y * h y)
  else if i ≠ 0 ∧ j ≠ 0 then 2 * h y * ch.Γs y 0 i j else 0

lemma e0dY_symm (h : E3 → ℂ) (y : E3) (i j : Fin 3) : e0dY ch h y i j = e0dY ch h y j i :=
  e0odot_symm _ i j

lemma SigmaF_symm (F : ℝ) (h : E3 → ℂ) (y : E3) (i j : Fin 3) :
    SigmaF ch F h y i j = SigmaF ch F h y j i := by
  unfold SigmaF ScatChart.Γs
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, add_comm]

omit ch in
lemma inner_symPair (a : E3) (M : Fin 3 → Fin 3 → ℂ) (hM : ∀ i j, M i j = M j i) :
    ⟪symPair a, toSym6 M⟫_ℂ = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * M i j := by
  unfold symPair
  rw [inner_toSym6 _ (fun i j => by rw [mul_comm])]
  simp [unsym_toSym6 hM]

/-- **(I3) Scalar weighted integration by parts.** For a `C¹` scalar `h` with support in the
region, along a geodesic family whose curve leaves `tsupport h` for good,
`BF (e₀ ⊙ d_Y h) = BF (Σ_F h)`. The proof is `BF_dsF_eq_zero`'s: the difference of the integrands
is `e^{-F/x(z)} d/dt [2 γ̇₀ e^{F/x} h (γ t)]`, with `γ̇₀' = -Γ⁰(γ̇, γ̇)`. -/
theorem BF_e0dY (hg : fam.IsGeodesic) (hng : NormalGauge ch) (F : ℝ) {h : E3 → ℂ}
    (hh : ContDiff ℝ 1 h) (hhr : tsupport h ⊆ ch.region) {z : E3} {lam θ : ℝ}
    (hexit : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport h) :
    fam.BF F (fun y => toSym6 (e0dY ch h y)) z lam θ =
      fam.BF F (fun y => toSym6 (SigmaF ch F h y)) z lam θ := by
  obtain ⟨T, hT⟩ := hexit
  set γ := fam.γ z lam θ with hγ
  set vel := fam.vel z lam θ with hvel
  set Hh : E3 → ℂ := ex ch F * h with hHh
  have hHc : ContDiff ℝ 1 Hh := contDiff_mul_of_tsupport hh
    ((ch.contDiffOn_expC F).of_le (by norm_cast)) ch.isOpen_region hhr
  have hHd : Differentiable ℝ Hh := hHc.differentiable one_ne_zero
  have hγd : ∀ t, HasDerivAt γ (∑ i, vel t i • ch.frame (γ t) i) t := fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_γ fam z lam θ
  have hvc : Continuous vel := continuous_vel fam hg z lam θ
  have hvk : ∀ i, Continuous fun t => vel t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvc
  set acc : ℝ → ℝ := fun t => -∑ i, ∑ j, ch.Γ (γ t) 0 i j * vel t i * vel t j with hacc
  set f : ℝ → ℂ := fun t => (2 * ((vel t 0 : ℝ) : ℂ)) * Hh (γ t) with hf
  set f' : ℝ → ℂ := fun t => (2 * ((acc t : ℝ) : ℂ)) * Hh (γ t) +
    (2 * ((vel t 0 : ℝ) : ℂ)) * fderiv ℝ Hh (γ t) (∑ i, vel t i • ch.frame (γ t) i) with hf'
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun t => vel t 0) (acc t) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hg z lam θ t)
    exact (h1.ofReal_comp.const_mul 2).mul ((hHd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
  have hH0 : ∀ y ∉ tsupport h, Hh =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with y' hy'
    simp [hHh, hy']
  have hf'0 : ∀ t, γ t ∉ tsupport h → f' t = 0 := fun t ht => by
    simp [hf', (hH0 _ ht).self_of_nhds, (hH0 _ ht).fderiv_eq]
  have hf0 : ∀ t, γ t ∉ tsupport h → f t = 0 := fun t ht => by
    simp [hf, (hH0 _ ht).self_of_nhds]
  have hf'c : Continuous f' := by
    have hΓ : ∀ i j, Continuous fun t => ch.Γ (γ t) 0 i j := fun i j =>
      (ch.contDiff_Γ 0 i j).continuous.comp hγc
    have hacc_c : Continuous acc := (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hΓ i j).mul (hvk i)).mul (hvk j)).neg
    have hdir : Continuous fun t => ∑ i, vel t i • ch.frame (γ t) i :=
      continuous_finsetSum _ fun i _ =>
        (hvk i).smul (((ch.contDiff_frame i).continuous).comp hγc)
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp hacc_c)).mul
      (hHc.continuous.comp hγc)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp (hvk 0))).mul
        (((hHc.continuous_fderiv one_ne_zero).comp hγc).clm_apply hdir))
  have hint := integral_eq_zero_of_exit hT hderiv hf'c hf0 hf'0
  -- the pointwise identity
  have hpt : ∀ t, bfI fam F (fun y => toSym6 (e0dY ch h y)) z lam θ t =
      bfI fam F (fun y => toSym6 (SigmaF ch F h y)) z lam θ t +
        ((rexp (-F / ch.x z) : ℝ) : ℂ) * f' t := by
    intro t
    by_cases hp : γ t ∈ tsupport h
    swap
    · have hy0 : h (γ t) = 0 := image_eq_zero_of_notMem_tsupport hp
      have hd0 : fderiv ℝ h (γ t) = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 hp).fderiv_eq]; simp
      have hE : e0dY ch h (γ t) = fun _ _ => 0 := by
        funext i j; simp only [e0dY, e0odot, Vd, hd0]; split_ifs <;> simp
      have hS : SigmaF ch F h (γ t) = fun _ _ => 0 := by
        funext i j; simp only [SigmaF, Vd, hd0, hy0]; split_ifs <;> simp
      simp only [bfI, ← hγ, ← hvel, hE, hS, toSym6_zero, inner_zero_right, mul_zero, zero_add,
        hf'0 t hp]
    have hy : γ t ∈ ch.region := hhr hp
    set y := γ t with hy_def
    have hhy : DifferentiableAt ℝ h y := (hh.differentiable one_ne_zero) y
    have hey : DifferentiableAt ℝ (ex ch F) y := (hasFDerivAt_ex ch F hy).differentiableAt
    have hDH : ∀ d, fderiv ℝ Hh y d = ex ch F y * fderiv ℝ h y d + h y * fderiv ℝ (ex ch F) y d :=
      fun d => by rw [hHh, fderiv_mul hey hhy]; simp [smul_eq_mul]
    have hx0 : ch.x y ≠ 0 := (ch.x_pos y hy).ne'
    have hE0 : fderiv ℝ (ex ch F) y (ch.frame y 0) = ex ch F y * (-F : ℂ) := by
      rw [fderiv_ex ch F hy, hng.Vx0 y hy,
        show -F / ch.x y ^ 2 * ch.x y ^ 2 = -F by field_simp]; push_cast; ring
    have hEj : ∀ j, j ≠ 0 → fderiv ℝ (ex ch F) y (ch.frame y j) = 0 := fun j hj => by
      rw [fderiv_ex ch F hy, hng.Vxj y hy j hj]; simp
    have hrexp : ((rexp (F / ch.x y - F / ch.x z) : ℝ) : ℂ) =
        ((rexp (-F / ch.x z) : ℝ) : ℂ) * ex ch F y := by
      rw [ex, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    simp only [bfI, ← hγ, ← hvel, ← hy_def, indicator_of_mem hy, one_mul, hrexp,
      inner_symPair _ _ (e0dY_symm h y), inner_symPair _ _ (SigmaF_symm F h y)]
    simp only [hf', ← hy_def, hDH, Fin.sum_univ_three, hacc]
    simp only [e0dY, e0odot, SigmaF, ScatChart.Γs, Vd, hng.Γ000 y hy,
      hng.Γ00j y hy 1 (by decide), hng.Γ00j y hy 2 (by decide),
      hng.Γ0j0 y hy 1 (by decide), hng.Γ0j0 y hy 2 (by decide), hHh, Pi.mul_apply]
    simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Fin.isValue,
      Complex.ofReal_mul, ↓reduceIte, mul_zero, one_ne_zero, zero_add, Fin.reduceEq, add_zero,
      and_self, neg_mul, mul_neg, and_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, add_self_div_two, Complex.ofReal_add, Complex.ofReal_ofNat, zero_mul,
      neg_add_rev, map_add, map_smul, Complex.real_smul]
    rw [hE0, hEj 1 (by decide), hEj 2 (by decide)]
    ring
  rw [BF_eq_integral_bfI, BF_eq_integral_bfI]
  have hS : Integrable (bfI fam F (fun y => toSym6 (SigmaF ch F h y)) z lam θ) := by
    refine integrable_bfI fam hg F (C := tsupport h) (fun i j => ?_) (isClosed_tsupport h) hhr
      (fun y hy i j => ?_) ⟨T, hT⟩
    · have hVc : ∀ k, Continuous (Vd ch h k) := fun k =>
        (hh.continuous_fderiv one_ne_zero).clm_apply ((ch.contDiff_frame k).continuous)
      have hxc : ContinuousOn ch.x ch.region := ch.contDiffOn_x.continuousOn
      have hΓc : ∀ k l m, Continuous fun y => ch.Γs y k l m := fun k l m =>
        ((ch.contDiff_Γ k l m).continuous.add (ch.contDiff_Γ k m l).continuous).div_const _
      simp only [SigmaF]
      split_ifs
      · exact (continuousOn_const.mul (((hVc 0).continuousOn.sub
          (continuousOn_const.mul hh.continuous.continuousOn)).sub
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hxc)).mul
            hh.continuous.continuousOn)))
      · exact ((continuous_const.mul hh.continuous).mul
          (Complex.continuous_ofReal.comp (hΓc 0 i j))).continuousOn
      · exact continuousOn_const
    · have hy0 : h y = 0 := image_eq_zero_of_notMem_tsupport hy
      have hd0 : fderiv ℝ h y = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 hy).fderiv_eq]; simp
      simp only [SigmaF, Vd, hd0, hy0]; split_ifs <;> simp
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hS
    ((hf'c.integrable_of_hasCompactSupport ?_).const_mul _), integral_const_mul, hint,
    mul_zero, add_zero]
  exact HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => hf'0 t (hT t (by
    by_contra hc; exact ht (abs_le.1 (not_lt.1 hc))))

/-! ## (I0) for `C¹` one-forms, and (I4) -/

/-- **(I0), `C¹` form.** `BF_dsF_eq_zero` for a one-form with `C¹` components (not necessarily
`C^∞`), support in the region, along a curve that leaves `tsupport v` for good. -/
theorem BF_dsF_eq_zero_C1 (hg : fam.IsGeodesic) (F : ℝ) {v : E3 → Vec3C}
    (hv : ∀ k, ContDiff ℝ 1 fun y => v y k) (hvr : tsupport v ⊆ ch.region) {z : E3} {lam θ : ℝ}
    (hexit : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport v) :
    fam.BF F (ch.dsF F v) z lam θ = 0 := by
  obtain ⟨T, hT⟩ := hexit
  set γ := fam.γ z lam θ with hγ
  set vel := fam.vel z lam θ with hvel
  set w : E3 → Vec3C := fun y => ((rexp (F / ch.x y) : ℝ) : ℂ) • v y with hw
  have hwk : ∀ k, ContDiff ℝ 1 fun y => w y k := fun k => by
    have hsup : Function.support (fun y => v y k) ⊆ Function.support v := fun y hy h =>
      hy (by simp [h])
    have := contDiff_mul_of_tsupport (hv k) ((ch.contDiffOn_expC F).of_le (by norm_cast))
      ch.isOpen_region ((closure_mono hsup).trans hvr)
    simpa [hw] using this
  have hwd : ∀ k, Differentiable ℝ fun y => w y k := fun k => (hwk k).differentiable one_ne_zero
  have hγd : ∀ t, HasDerivAt γ (∑ i, vel t i • ch.frame (γ t) i) t := fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_γ fam z lam θ
  have hvc : Continuous vel := continuous_vel fam hg z lam θ
  have hvk : ∀ i, Continuous fun t => vel t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvc
  set acc : Fin 3 → ℝ → ℝ := fun k t => -∑ i, ∑ j, ch.Γ (γ t) k i j * vel t i * vel t j with hacc
  set f : ℝ → ℂ := fun t => ∑ k, ((vel t k : ℝ) : ℂ) * w (γ t) k with hf
  set f' : ℝ → ℂ := fun t => ∑ k, (((acc k t : ℝ) : ℂ) * w (γ t) k +
    ((vel t k : ℝ) : ℂ) * fderiv ℝ (fun y => w y k) (γ t) (∑ i, vel t i • ch.frame (γ t) i))
    with hf'
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t => vel t k) (acc k t) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hg z lam θ t)
    exact h1.ofReal_comp.mul ((hwd k (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
  have hw0 : ∀ y ∉ tsupport v, ∀ k, w y k = 0 := fun y hy k =>
    (ch.conjField_eventually_zero F hy k).self_of_nhds
  have hdw0 : ∀ y ∉ tsupport v, ∀ k, fderiv ℝ (fun y => w y k) y = 0 := fun y hy k => by
    rw [(ch.conjField_eventually_zero F hy k).fderiv_eq]; simp
  have hf'0 : ∀ t, γ t ∉ tsupport v → f' t = 0 := fun t ht => by
    simp [hf', hw0 _ ht, hdw0 _ ht]
  have hf0 : ∀ t, γ t ∉ tsupport v → f t = 0 := fun t ht => by simp [hf, hw0 _ ht]
  have hf'c : Continuous f' := by
    refine continuous_finsetSum _ fun k _ => ?_
    have hΓ : ∀ i j, Continuous fun t => ch.Γ (γ t) k i j := fun i j =>
      (ch.contDiff_Γ k i j).continuous.comp hγc
    have hacc_c : Continuous (acc k) := (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hΓ i j).mul (hvk i)).mul (hvk j)).neg
    have hdir : Continuous fun t => ∑ i, vel t i • ch.frame (γ t) i :=
      continuous_finsetSum _ fun i _ =>
        (hvk i).smul (((ch.contDiff_frame i).continuous).comp hγc)
    exact ((Complex.continuous_ofReal.comp hacc_c).mul ((hwk k).continuous.comp hγc)).add
      ((Complex.continuous_ofReal.comp (hvk k)).mul
        ((((hwk k).continuous_fderiv one_ne_zero).comp hγc).clm_apply hdir))
  have hint := integral_eq_zero_of_exit hT hderiv hf'c hf0 hf'0
  have hpt : ∀ t, ch.region.indicator (fun _ => (1 : ℂ)) (γ t) *
      ((rexp (F / ch.x (γ t) - F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (vel t), ch.dsF F v (γ t)⟫_ℂ = ((rexp (-F / ch.x z) : ℝ) : ℂ) * f' t := by
    intro t
    by_cases hp : γ t ∈ tsupport v
    swap
    · rw [ch.dsF_eq_zero_of_notMem F hp, hf'0 t hp]; simp
    rw [indicator_of_mem (hvr hp), one_mul]
    have hsym := ch.dsym_symm w (γ t)
    simp only [ScatChart.dsF, ← hw, inner_smul_right, symPair]
    rw [inner_toSym6 (fun i j => ((vel t i * vel t j : ℝ) : ℂ)) (fun i j => by rw [mul_comm])]
    simp only [unsym_toSym6 hsym, Complex.conj_ofReal]
    have hex : rexp (F / ch.x (γ t) - F / ch.x z) * rexp (-F / ch.x (γ t)) =
        rexp (-F / ch.x z) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hf', map_sum, map_smul, Complex.real_smul]
    simp only [hacc, ScatChart.dsym, ScatChart.frameD, ScatChart.Γs, Fin.sum_univ_three]
    rw [← hex]
    push_cast
    ring
  unfold CurveFamily.BF
  exact (integral_congr_ae (Eventually.of_forall hpt)).trans
    (by rw [integral_const_mul, hint, mul_zero])

/-- Off `tsupport w`, `w` and everything built from it by frame derivatives vanish nearby. -/
lemma Vd_eventually_zero {w : E3 → ℂ} {y : E3} (hy : y ∉ tsupport w) (k : Fin 3) :
    Vd ch w k =ᶠ[𝓝 y] fun _ => 0 := by
  have h0 := notMem_tsupport_iff_eventuallyEq.1 hy
  filter_upwards [h0.fderiv (𝕜 := ℝ)] with y' hy'
  simp [Vd, hy']

lemma contDiff_Vd {n : ℕ} {w : E3 → ℂ} (hw : ContDiff ℝ (n + 1) w) (hn : n ≤ 2) (k : Fin 3) :
    ContDiff ℝ n (Vd ch w k) :=
  (hw.fderiv_right (m := n) le_rfl).clm_apply ((ch.contDiff_frame k).of_le (by exact_mod_cast hn))

/-- **(I4) The `u₂` identity.** For a `C²` scalar `w` with support in the region, along a geodesic
family whose curve leaves `tsupport w` for good,
`BF (d^s_Y d_Y w) = -½ BF (Σ_F ((V₀ - F) w)) + BF (e₀ ⊙ 𝒮 d_Y w)`. -/
theorem BF_dsYdY (hg : fam.IsGeodesic) (hng : NormalGauge ch) (F : ℝ) {w : E3 → ℂ}
    (hw : ContDiff ℝ 2 w) (hwr : tsupport w ⊆ ch.region) {z : E3} {lam θ : ℝ}
    (hexit : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport w) :
    fam.BF F (fun y => toSym6 (tanPart (ch.dsym (dY ch w) y))) z lam θ =
      -(1 / 2) * fam.BF F (fun y => toSym6 (SigmaF ch F (fun y => Vd ch w 0 y - F * w y) y))
        z lam θ + fam.BF F (fun y => toSym6 (e0odot (shapeDY ch w y))) z lam θ := by
  set h : E3 → ℂ := fun y => Vd ch w 0 y - F * w y with hh_def
  set v : E3 → Vec3C := dY ch w with hv_def
  have hVd1 : ∀ k, ContDiff ℝ 1 (Vd ch w k) := fun k => contDiff_Vd (n := 1) hw (by norm_num) k
  have hvk : ∀ k, ContDiff ℝ 1 fun y => v y k := fun k => by
    by_cases hk : k = 0
    · subst hk; simpa [hv_def, dY] using (contDiff_const (c := (0 : ℂ)))
    · simpa [hv_def, dY, hk] using hVd1 k
  have hh1 : ContDiff ℝ 1 h := (hVd1 0).sub (contDiff_const.mul (hw.of_le (by norm_num)))
  -- everything vanishes off `tsupport w`
  have hw0 : ∀ y ∉ tsupport w, w =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.1 hy
  have hv0 : ∀ y ∉ tsupport w, v =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    have := fun k => Vd_eventually_zero (ch := ch) hy k
    filter_upwards [this 1, this 2] with y' h1 h2
    ext k; fin_cases k <;> simp [hv_def, dY, h1, h2]
  have hh0 : ∀ y ∉ tsupport w, h =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [Vd_eventually_zero (ch := ch) hy 0, hw0 y hy] with y' h1 h2
    simp [hh_def, h1, h2]
  have hsub : ∀ {φ : E3 → ℂ}, (∀ y ∉ tsupport w, φ =ᶠ[𝓝 y] fun _ => 0) →
      tsupport φ ⊆ tsupport w := fun hφ y hy => by
    by_contra hc; exact (notMem_tsupport_iff_eventuallyEq.2 (hφ y hc)) hy
  have hvsupp : tsupport v ⊆ tsupport w := fun y hy => by
    by_contra hc; exact (notMem_tsupport_iff_eventuallyEq.2 (hv0 y hc)) hy
  have hhsupp : tsupport h ⊆ tsupport w := hsub hh0
  obtain ⟨T, hT⟩ := hexit
  have hexit_v : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport v :=
    ⟨T, fun t ht hc => hT t ht (hvsupp hc)⟩
  have hexit_h : ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport h :=
    ⟨T, fun t ht hc => hT t ht (hhsupp hc)⟩
  have hI0 := BF_dsF_eq_zero_C1 fam hg F hvk (hvsupp.trans hwr) hexit_v
  have hI3 := BF_e0dY fam hg hng F hh1 (hhsupp.trans hwr) hexit_h
  -- the matrices
  set Mt : E3 → Fin 3 → Fin 3 → ℂ := fun y => tanPart (ch.dsym v y) with hMt
  set Me : E3 → Fin 3 → Fin 3 → ℂ := fun y => e0dY ch h y with hMe
  set Ms : E3 → Fin 3 → Fin 3 → ℂ := fun y => e0odot (shapeDY ch w y) with hMs
  -- pointwise split of the integrand
  have hsplit : ∀ t, bfI fam F (ch.dsF F v) z lam θ t =
      bfI fam F (fun y => toSym6 (Mt y)) z lam θ t +
        (1 / 2) * bfI fam F (fun y => toSym6 (Me y)) z lam θ t -
          bfI fam F (fun y => toSym6 (Ms y)) z lam θ t := by
    intro t
    set y := fam.γ z lam θ t with hy_def
    by_cases hy : y ∈ ch.region
    swap
    · simp [bfI, ← hy_def, indicator_of_notMem hy]
    have htan : IsTangential v := fun y => by simp [hv_def, dY]
    have hvd : ∀ k, DifferentiableAt ℝ (fun y => v y k) y := fun k =>
      ((hvk k).differentiable one_ne_zero) y
    have hmat : ∀ i j, unsym (ch.dsF F v y) i j = Mt y i j + (1 / 2) * Me y i j - Ms y i j := by
      intro i j
      rw [unsym_dsF_tangential hng F htan hy hvd]
      have hm : ∀ j, j ≠ 0 → mF ch F v y j = Vd ch h j y / 2 - shapeDY ch w y j :=
        fun j hj => mF_dY hng F hw hy hj
      simp only [hMt, hMe, hMs, e0dY, e0odot]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, hm] <;> ring
    have hval : ch.dsF F v y = toSym6 (Mt y) + (1 / 2 : ℂ) • toSym6 (Me y) - toSym6 (Ms y) := by
      rw [← toSym6_unsym (ch.dsF F v y)]
      ext k
      simp only [toSym6, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmat]
      ring
    simp only [bfI, ← hy_def, hval, inner_add_right, inner_sub_right, inner_smul_right]
    ring
  -- integrability
  have hcont : ∀ (M : E3 → Fin 3 → Fin 3 → ℂ), (∀ i j, Continuous fun y => M y i j) →
      (∀ y ∉ tsupport w, ∀ i j, M y i j = 0) →
      Integrable (bfI fam F (fun y => toSym6 (M y)) z lam θ) := fun M hM hM0 =>
    integrable_bfI fam hg F (fun i j => (hM i j).continuousOn) (isClosed_tsupport w) hwr hM0
      ⟨T, hT⟩
  have hfD : ∀ i k, Continuous fun y => ch.frameD v y i k := fun i k =>
    ((hvk k).continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous
  have hΓs : ∀ k l m, Continuous fun y => ch.Γs y k l m := fun k l m =>
    ((ch.contDiff_Γ k l m).continuous.add (ch.contDiff_Γ k m l).continuous).div_const _
  have hvc : ∀ k, Continuous fun y => v y k := fun k => (hvk k).continuous
  have hfD0 : ∀ y ∉ tsupport w, ∀ i k, ch.frameD v y i k = 0 := fun y hy i k => by
    have : (fun y => v y k) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hv0 y hy] with y' hy'; simp [hy']
    simp [ScatChart.frameD, this.fderiv_eq]
  have hIt : Integrable (bfI fam F (fun y => toSym6 (Mt y)) z lam θ) := by
    refine hcont Mt (fun i j => ?_) (fun y hy i j => ?_)
    · simp only [hMt, tanPart, ScatChart.dsym]
      split_ifs
      · exact continuous_const
      · exact (((hfD i j).add (hfD j i)).div_const _).sub (continuous_finsetSum _ fun k _ =>
          (Complex.continuous_ofReal.comp (hΓs k i j)).mul (hvc k))
    · simp only [hMt, tanPart, ScatChart.dsym, hfD0 y hy, (hv0 y hy).self_of_nhds]
      simp
  have hIe : Integrable (bfI fam F (fun y => toSym6 (Me y)) z lam θ) := by
    refine hcont Me (fun i j => ?_) (fun y hy i j => ?_)
    · have : ∀ k, Continuous (Vd ch h k) := fun k =>
        (hh1.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame k).continuous
      simp only [hMe, e0dY, e0odot]
      split_ifs <;> first | exact continuous_const | exact this _
    · have : ∀ k, Vd ch h k y = 0 := fun k => by
        simp [Vd, (hh0 y hy).fderiv_eq]
      simp only [hMe, e0dY, e0odot, this]; split_ifs <;> rfl
  have hIs : Integrable (bfI fam F (fun y => toSym6 (Ms y)) z lam θ) := by
    refine hcont Ms (fun i j => ?_) (fun y hy i j => ?_)
    · have hS : ∀ j, Continuous fun y => shapeDY ch w y j := fun j => by
        simp only [shapeDY, shapeOp]
        split_ifs
        · exact continuous_const
        · exact continuous_finsetSum _ fun k _ =>
            (Complex.continuous_ofReal.comp (ch.contDiff_Γ k j 0).continuous).mul (hvc k)
      simp only [hMs, e0odot]
      split_ifs <;> first | exact continuous_const | exact hS _
    · have : ∀ j, shapeDY ch w y j = 0 := fun j => by
        simp [shapeDY, ← hv_def, (hv0 y hy).self_of_nhds]
      simp only [hMs, e0odot, this]; split_ifs <;> rfl
  -- assemble
  rw [BF_eq_integral_bfI] at hI0 hI3 ⊢
  rw [BF_eq_integral_bfI, BF_eq_integral_bfI]
  have hAB : Integrable fun t => bfI fam F (fun y => toSym6 (Mt y)) z lam θ t +
      (1 / 2) * bfI fam F (fun y => toSym6 (Me y)) z lam θ t := hIt.add (hIe.const_mul _)
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_sub hAB hIs,
    integral_add hIt (hIe.const_mul _), integral_const_mul] at hI0
  change ∫ t, bfI fam F (fun y => toSym6 (Me y)) z lam θ t = _ at hI3
  rw [hI3, BF_eq_integral_bfI] at hI0
  linear_combination hI0

/-! ## (I5) Launch weights -/

omit ch in
/-- An operator on transforms `b z λ θ` that reads `b` only at its own base point `z`. -/
def ReadsAtBase {V : Type*} (N : (E3 → ℝ → ℝ → ℂ) → E3 → V) : Prop :=
  ∀ b b' z, (∀ lam θ, b z lam θ = b' z lam θ) → N b z = N b' z

omit ch in
/-- The launch-point operator with any launch weight `W z λ θ` and launch tensor `p` (this is
`KernelToBox3D.normalFnW W p` verbatim, so `normalFnW` inherits the lemma by `rfl`) reads at the
base point. -/
theorem readsAtBase_launch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : E3 → ℝ → ℝ → ℝ) (p : E3 → ℝ → ℝ → V) :
    ReadsAtBase (fun (b : E3 → ℝ → ℝ → ℂ) (z : E3) =>
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ, ((W z l θ : ℝ) * b z l θ : ℂ) • p z l θ) := by
  intro b b' z hb
  simp only [hb]

omit ch in
/-- **(I5)** A base-point operator inherits every pointwise identity of the transform. -/
theorem launch_congr {V : Type*} {N : (E3 → ℝ → ℝ → ℂ) → E3 → V} (hN : ReadsAtBase N)
    {b b' : E3 → ℝ → ℝ → ℂ} {z : E3} (h : ∀ lam θ, b z lam θ = b' z lam θ) : N b z = N b' z :=
  hN b b' z h

/-- **(I5) for (I0).** A base-point operator kills `BF (dsF v)` at `z`, for a `C¹` one-form `v`
whose curves from `z` all leave `tsupport v`. -/
theorem launch_dsF_eq_zero {V : Type*} {N : (E3 → ℝ → ℝ → ℂ) → E3 → V} (hN : ReadsAtBase N)
    (hg : fam.IsGeodesic) (F : ℝ) {v : E3 → Vec3C} (hv : ∀ k, ContDiff ℝ 1 fun y => v y k)
    (hvr : tsupport v ⊆ ch.region) {z : E3}
    (hexit : ∀ lam θ, ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport v) :
    N (fam.BF F (ch.dsF F v)) z = N (fun _ _ _ => 0) z :=
  launch_congr hN fun lam θ => BF_dsF_eq_zero_C1 fam hg F hv hvr (hexit lam θ)

/-- **(I5) for (I3).** -/
theorem launch_e0dY {V : Type*} {N : (E3 → ℝ → ℝ → ℂ) → E3 → V} (hN : ReadsAtBase N)
    (hg : fam.IsGeodesic) (hng : NormalGauge ch) (F : ℝ) {h : E3 → ℂ} (hh : ContDiff ℝ 1 h)
    (hhr : tsupport h ⊆ ch.region) {z : E3}
    (hexit : ∀ lam θ, ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport h) :
    N (fam.BF F (fun y => toSym6 (e0dY ch h y))) z =
      N (fam.BF F (fun y => toSym6 (SigmaF ch F h y))) z :=
  launch_congr hN fun lam θ => BF_e0dY fam hg hng F hh hhr (hexit lam θ)

/-- **(I5) for (I4).** -/
theorem launch_dsYdY {V : Type*} {N : (E3 → ℝ → ℝ → ℂ) → E3 → V} (hN : ReadsAtBase N)
    (hg : fam.IsGeodesic) (hng : NormalGauge ch) (F : ℝ) {w : E3 → ℂ} (hw : ContDiff ℝ 2 w)
    (hwr : tsupport w ⊆ ch.region) {z : E3}
    (hexit : ∀ lam θ, ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ tsupport w) :
    N (fam.BF F (fun y => toSym6 (tanPart (ch.dsym (dY ch w) y)))) z =
      N (fun z lam θ =>
        -(1 / 2) * fam.BF F (fun y => toSym6 (SigmaF ch F (fun y => Vd ch w 0 y - F * w y) y))
          z lam θ + fam.BF F (fun y => toSym6 (e0odot (shapeDY ch w y))) z lam θ) z :=
  launch_congr hN fun lam θ => BF_dsYdY fam hg hng F hw hwr (hexit lam θ)

omit ch in
/-- **Control: a time weight breaks (I0).** The mechanism of (I0) is `∫ f' = 0` for a primitive
vanishing at both exits. For `f(t) = (1 - t²)²` on `[-1, 1]` (`f = f' = 0` at `±1`), `∫ f' = 0`
but the time-weighted `∫ t f'(t) dt = -16/15 ≠ 0`: a weight `a(γ t)` inside the `t`-integral is
not a launch weight, and (I0)-(I5) do not pass to it. -/
theorem control_time_weight :
    (∫ t in (-1 : ℝ)..1, (-4 * t * (1 - t ^ 2))) = 0 ∧
      (∫ t in (-1 : ℝ)..1, t * (-4 * t * (1 - t ^ 2))) = -16 / 15 := by
  constructor
  · have : (fun t : ℝ => -4 * t * (1 - t ^ 2)) = fun t => -4 * t + 4 * t ^ 3 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  · have : (fun t : ℝ => t * (-4 * t * (1 - t ^ 2))) = fun t => -4 * t ^ 2 + 4 * t ^ 4 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    norm_num

/-! ## Non-vacuity and controls -/

section Witness

/-- The frame `(z₀² e₀, z₀ e₁, z₀ e₂)`: the scattering frame `(x² ∂_x, x ∂_{y₁}, x ∂_{y₂})` of
the flat metric with `x = z₀`. -/
def flatFrame (z : E3) (i : Fin 3) : E3 :=
  (if i = 0 then z 0 ^ 2 else z 0) • EuclideanSpace.single i (1 : ℝ)

/-- The connection coefficients of the flat connection in `flatFrame`:
`∇_{V₀}V₀ = 2x V₀`, `∇_{V₀}V_j = x V_j`, all others `0`. -/
def flatΓ (z : E3) (k i j : Fin 3) : ℝ :=
  if k = 0 ∧ i = 0 ∧ j = 0 then 2 * z 0 else if k ≠ 0 ∧ i = 0 ∧ j = k then z 0 else 0

/-- The centre `(1/2, 0, 0)` of the witness region. -/
def flatCentre : E3 := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma contDiff_flatFrame (i : Fin 3) : ContDiff ℝ ∞ fun z => flatFrame z i := by
  unfold flatFrame
  split_ifs
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).smul contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const

lemma exists_flatFrame_bound : ∃ C, ∀ z ∈ Metric.closedBall flatCentre (1 / 4), ∀ i : Fin 3,
    ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun z => flatFrame z i) z‖ ≤ C := by
  have hc : Continuous fun z => ∑ i : Fin 3, ∑ m : Fin 3,
      ‖iteratedFDeriv ℝ (m : ℕ) (fun z => flatFrame z i) z‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun m _ =>
      ((contDiff_flatFrame i).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall flatCentre (1 / 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun z hz i m hm => ?_⟩
  have h1 := hC z hz
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _)] at h1
  refine le_trans ?_ h1
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun m : Fin 3 =>
      ‖iteratedFDeriv ℝ (m : ℕ) (fun z => flatFrame z i) z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (⟨m, by omega⟩ : Fin 3))

lemma flat_x_pos {z : E3} (hz : z ∈ Metric.ball flatCentre (1 / 4)) : 1 / 4 < z 0 := by
  have h := PiLp.norm_apply_le (z - flatCentre) 0
  have h2 : ‖z - flatCentre‖ < 1 / 4 := by rw [← dist_eq_norm]; exact hz
  have h3 : |z 0 - 1 / 2| < 1 / 4 := by
    have := lt_of_le_of_lt h h2
    simpa [flatCentre, Real.norm_eq_abs] using this
  linarith [(abs_lt.1 h3).1]

/-- **Non-vacuity of `NormalGauge`.** The flat metric on the ball `B((1/2, 0, 0), 1/4)` with
`x = z₀` and the scattering frame `flatFrame`. -/
def flatChart : ScatChart where
  x z := z 0
  region := Metric.ball flatCentre (1 / 4)
  frame := flatFrame
  Γ := flatΓ
  g _ := innerSL ℝ
  frameC2 := Classical.choose exists_flatFrame_bound
  isOpen_region := Metric.isOpen_ball
  contDiffOn_x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  x_pos z hz := lt_trans (by norm_num) (flat_x_pos hz)
  contDiff_frame i := (contDiff_flatFrame i).of_le (by norm_cast)
  frame_bound z hz i m hm :=
    Classical.choose_spec exists_flatFrame_bound z (Metric.ball_subset_closedBall hz) i m hm
  contDiff_Γ k i j := by
    unfold flatΓ
    split_ifs
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact contDiff_const
  contDiff_g := contDiff_const
  g_symm _ a b := real_inner_comm b a
  g_pos _ a ha := real_inner_self_pos.2 ha

lemma fderiv_flatFrame (z d : E3) (i : Fin 3) :
    fderiv ℝ (fun y => flatFrame y i) z d =
      (if i = 0 then 2 * z 0 * d 0 else d 0) • EuclideanSpace.single i (1 : ℝ) := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := z)
  unfold flatFrame
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true]
    have := ((hp.pow 2).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    rw [show (fun y : E3 => y 0 ^ 2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      fun y => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y ^ 2 •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from rfl, this.fderiv]
    simp
  · simp only [hi, ite_false]
    have := hp.smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [show (fun y : E3 => y 0 • EuclideanSpace.single i (1 : ℝ)) =
      fun y => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y •
        EuclideanSpace.single i (1 : ℝ) from rfl, this.fderiv]
    simp

/-- `flatChart` is in the normal gauge. -/
theorem normalGauge_flatChart : NormalGauge flatChart := by
  have hx : ∀ z d : E3, fderiv ℝ flatChart.x z d = d 0 := fun z d => by
    change fderiv ℝ (fun y : E3 => y 0) z d = d 0
    rw [show (fun y : E3 => y 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  refine ⟨fun z _ => ?_, fun z _ j hj => ?_, fun z _ k hk => ?_, fun z _ j hj => ?_,
    fun z _ j hj => ?_, fun z _ => ?_, fun z _ j hj => ?_, fun z _ j k hj hk => ?_⟩
  · rw [hx]; simp [flatChart, flatFrame]
  · rw [hx]; simp [flatChart, flatFrame, hj, Ne.symm hj]
  · simp [flatChart, flatΓ, hk, Ne.symm hk]
  · simp [flatChart, flatΓ, hj]
  · simp [flatChart, flatΓ, hj]
  · simp [flatChart, flatΓ]
  · change fderiv ℝ (fun y => flatFrame y j) z (flatFrame z 0) -
      fderiv ℝ (fun y => flatFrame y 0) z (flatFrame z j) = z 0 • flatFrame z j
    rw [fderiv_flatFrame, fderiv_flatFrame]
    simp [flatFrame, hj, Ne.symm hj, smul_smul]; ring_nf
  · simp only [flatChart, flatΓ]
    by_cases hjk : j = k
    · subst hjk; simp [hj]
    · simp [hj, hk, hjk]

/-- `flatChart` with `Γ¹_00` changed to `1` (every other field of `NormalGauge` still holds). -/
def badChart : ScatChart :=
  { flatChart with
    Γ := fun z k i j => flatΓ z k i j + if k = 1 ∧ i = 0 ∧ j = 0 then 1 else 0
    contDiff_Γ := fun k i j => (flatChart.contDiff_Γ k i j).add contDiff_const }

/-- **Control: (I1) needs `Γ^k_00 = 0`.** On `badChart` the constant tangential field `e₁` has
`(dsF e₁)₀₀ = -1`, while the right side of (I1) has `(00)` entry `0`. -/
theorem control_Γk00 (F : ℝ) :
    let v : E3 → Vec3C := fun _ => EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
    IsTangential v ∧ flatCentre ∈ badChart.region ∧
      unsym (badChart.dsF F v flatCentre) 0 0 ≠
        tanPart (badChart.dsym v flatCentre) 0 0 + e0odot (mF badChart F v flatCentre) 0 0 := by
  intro v
  have hc : flatCentre ∈ badChart.region := Metric.mem_ball_self (by norm_num)
  refine ⟨fun z => by simp [v], hc, ?_⟩
  rw [unsym_dsF_eq badChart F hc (fun k => differentiableAt_const _)]
  simp [ScatChart.dsym, ScatChart.frameD, ScatChart.Γs, badChart, flatChart, flatΓ,
    tanPart, e0odot]

end Witness

end MathlibExt.Analysis.Scattering.NormalGaugeIdentities3D
