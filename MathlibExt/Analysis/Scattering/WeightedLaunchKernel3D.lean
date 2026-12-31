/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

/-!
# The weighted normal operator in launch-kernel form (nonlinear rigidity, W2)

Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), `thm:X-ray-weights`, `eq:tilde-I-defn`) reduce
nonlinear boundary rigidity to a WEIGHTED system of X-ray transforms
`Ĩ_i u = ∑_j ∫ A^j_i(Z(t), τ) u_j(γ(t))(γ', γ') dt` with weights `A^j_i = -½δ + O(√δ)` read at
the curve point `Z(t)` (point, covector) and its forward exit time `τ`, and study
`N_{J,F} = e^{-F/x} L Ĩ e^{F/x}`. In the launch form of the tensor line (`KernelToBox3D.normalFn`,
`LaunchKernelCoV3D.launchKernel`), the weight is a MULTIPLIER `w_ij(z, q)` of the launch amplitude:
for a launch `q = (θ, λ, s)` from the output point `z`, `w_ij(z, q) = A^j_i` at the point and
covector of the curve `γ_q(s)` and its forward exit time (oriented by the launch, both sheets).
So the `(i, k), (j, l)` block of `N_{J,F}` is `launchKernel (w_ij · A_kl)` with `A_kl` the
amplitude of `N` (`W′ · conj · p_k · q_l`, K2B-2b).

## Main results

* `launchKernel_mul_eq`: the kernel of `w · A` is the launch density times the two sheet values
  `w(q₊) A(q₊) + w(q₋) A(q₋)`; `launchKernel_add`, `launchKernel_const_mul`,
  `launchKernel_weight_split` (`= c · K_A + K_{(w-c)A}`, SUV's `Ñ_F - N_F ⊗ I`) and
  `abs_launchKernel_mul_le` (`|K_{wA}| ≤ M · K_{|A|}` when `|w| ≤ M`).
* `integral_weighted_twoSheet_eq_kernel`, `integral_weighted_system_eq_kernel`: the near part of
  the weighted launch-form operator, and of the whole `n × 6` system, is the kernel operator of
  `launchKernel (w · A)`.
* `frozenAmp_flip`: the frozen own-bend amplitude takes the same value on the two sheets.
* `frozen_weighted_launchKernel_eq` (**frozen limit with a multiplier**): at the frozen model the
  kernel of `w · frozenAmp` is EXACTLY the sheet average `(w(q₊) + w(q₋)) / 2` times
  `frozenNormalKernel`. `frozen_weighted_const`: a sheet-even multiplier `c` (SUV's leading
  `-½δ`) gives `c · frozenNormalKernel`. `frozen_weighted_odd`: a sheet-odd one gives `0`.
* `phaseWeight`, `measurable_phaseWeight`, `abs_phaseWeight_sub_le`: a phase-space weight
  `a(x, ξ, τ)` composed with the curve data is an admissible multiplier, with its sup bound
  (planner RULING 13; W1b's `a_δ(p) = W(p, exitTime δ p)` plugs in here).
* `weighted_ibp` (statement check for `I ∘ dˢ`): along the WHOLE curve, `∫ a φ' = -∫ a' φ` for
  `C¹` weights `a` (smooth cutoffs included) when `φ` vanishes at the curve's ends; controls
  `cut_breaks_ibp` (a region indicator breaks it) and `uncut_ibp_control`.

No mathematical novelty is claimed: linearity and the model computation of SUV.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D

open MeasureTheory Real Set Metric

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply ownBendWeight)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (frozenNormalKernel
  kernelTensorVec kernelTensorVec_neg)

/-! ## The kernel of a multiplied amplitude -/

/-- The two sheet launch coordinates of `y`: `q₊` read off `v = D⁻¹ ψ y`. -/
def sheetPos (d : Fin 3 → ℝ) (ψz : E3 → E3) (y : E3) : ℝ × ℝ × ℝ := launchCoord d ψz y

/-- The second sheet's launch coordinates `q₋`, read off `-v` and flipped to `s < 0`. -/
def sheetNeg (d : Fin 3 → ℝ) (ψz : E3 → E3) (y : E3) : ℝ × ℝ × ℝ :=
  flipS (launchCoord d (fun y => -ψz y) y)

/-- The kernel of `w · A`: the launch density times the two sheet values. -/
theorem launchKernel_mul_eq (d : Fin 3 → ℝ) (e ψz : E3 → E3) (w A : ℝ × ℝ × ℝ → ℝ) (y : E3) :
    launchKernel d e ψz (fun q => w q * A q) y =
      launchDens d e ψz y * (w (sheetPos d ψz y) * A (sheetPos d ψz y) +
        w (sheetNeg d ψz y) * A (sheetNeg d ψz y)) := rfl

theorem launchKernel_add (d : Fin 3 → ℝ) (e ψz : E3 → E3) (A B : ℝ × ℝ × ℝ → ℝ) (y : E3) :
    launchKernel d e ψz (fun q => A q + B q) y =
      launchKernel d e ψz A y + launchKernel d e ψz B y := by
  simp only [launchKernel]; ring

theorem launchKernel_const_mul (d : Fin 3 → ℝ) (e ψz : E3 → E3) (c : ℝ) (A : ℝ × ℝ × ℝ → ℝ)
    (y : E3) : launchKernel d e ψz (fun q => c * A q) y = c * launchKernel d e ψz A y := by
  simp only [launchKernel]; ring

/-- **The split behind SUV's `Ñ_F - N_F ⊗ I`**: the multiplied kernel is `c` times the unweighted
one plus the kernel of the remainder multiplier `w - c`. -/
theorem launchKernel_weight_split (d : Fin 3 → ℝ) (e ψz : E3 → E3) (w A : ℝ × ℝ × ℝ → ℝ) (c : ℝ)
    (y : E3) :
    launchKernel d e ψz (fun q => w q * A q) y =
      c * launchKernel d e ψz A y + launchKernel d e ψz (fun q => (w q - c) * A q) y := by
  simp only [launchKernel]; ring

/-- One sheet of a multiplier bounded on the support of the amplitude:
`|w q · A q| ≤ M |A q|` when `|w q| ≤ M` wherever `A q ≠ 0`. -/
theorem abs_mul_le_of_supp {w A : ℝ × ℝ × ℝ → ℝ} {M : ℝ} (hw : ∀ q, A q ≠ 0 → |w q| ≤ M)
    (q : ℝ × ℝ × ℝ) : |w q * A q| ≤ M * |A q| := by
  by_cases hA : A q = 0
  · simp [hA]
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw q hA) (abs_nonneg _)

/-- A multiplier bounded on the support of the amplitude (review R1 of #1747): `|K_{wA}| ≤
M · K_{|A|}` when `|w| ≤ M` at every launch where `A ≠ 0`. SUV's closeness `|A - c| ≤ ε` holds only
there (on `supp f`, `t̂ ≤ T₀`), so this is the form W5 consumes. -/
theorem abs_launchKernel_mul_le_supp (d : Fin 3 → ℝ) (e ψz : E3 → E3) {w : ℝ × ℝ × ℝ → ℝ}
    (A : ℝ × ℝ × ℝ → ℝ) {M : ℝ} (hw : ∀ q, A q ≠ 0 → |w q| ≤ M) (y : E3) :
    |launchKernel d e ψz (fun q => w q * A q) y| ≤
      M * launchKernel d e ψz (fun q => |A q|) y := by
  have hD := launchDens_nonneg d e ψz y
  rw [launchKernel_mul_eq]
  simp only [launchKernel]
  rw [abs_mul, abs_of_nonneg hD]
  have h1 := abs_add_le (w (sheetPos d ψz y) * A (sheetPos d ψz y))
    (w (sheetNeg d ψz y) * A (sheetNeg d ψz y))
  have h2 := abs_mul_le_of_supp hw (sheetPos d ψz y)
  have h3 := abs_mul_le_of_supp hw (sheetNeg d ψz y)
  calc launchDens d e ψz y * |w (sheetPos d ψz y) * A (sheetPos d ψz y) +
        w (sheetNeg d ψz y) * A (sheetNeg d ψz y)|
      ≤ launchDens d e ψz y * (M * |A (sheetPos d ψz y)| + M * |A (sheetNeg d ψz y)|) :=
        mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hD
    _ = M * (launchDens d e ψz y * (|A (launchCoord d ψz y)| +
        |A (flipS (launchCoord d (fun y => -ψz y) y))|)) := by
        simp only [sheetPos, sheetNeg]; ring

/-- A bounded multiplier: `|K_{wA}| ≤ M · K_{|A|}` when `|w| ≤ M` on both sheets' coordinates. -/
theorem abs_launchKernel_mul_le (d : Fin 3 → ℝ) (e ψz : E3 → E3) {w : ℝ × ℝ × ℝ → ℝ}
    (A : ℝ × ℝ × ℝ → ℝ) {M : ℝ} (hw : ∀ q, |w q| ≤ M) (y : E3) :
    |launchKernel d e ψz (fun q => w q * A q) y| ≤
      M * launchKernel d e ψz (fun q => |A q|) y :=
  abs_launchKernel_mul_le_supp d e ψz A (fun q _ => hw q) y

/-! ## The weighted operator's near part is a kernel operator -/

/-- **W2, one block.** The near part of the launch-form operator with amplitude `w · A`
(multiplier `w(q)` read on the curve of launch `q`, both sheets) is the kernel operator of
`launchKernel (w · A)`. -/
theorem integral_weighted_twoSheet_eq_kernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {w A : ℝ × ℝ × ℝ → ℝ} (hw : Measurable w) (hA : Measurable A) {u : E3 → E}
    (hu : StronglyMeasurable u)
    (hpos : Integrable (fun q => (w q * A q) • u (curvePt d e q))
      (launchVol.restrict (nearDom d ρ)))
    (hneg : Integrable (fun q => (w (flipS q) * A (flipS q)) • u (e (-diagLin d (launchPt q))))
      (launchVol.restrict (nearDom d ρ))) :
    (∫ q in nearDom d ρ, (w q * A q) • u (curvePt d e q) ∂launchVol) +
        ∫ q in nearDom d ρ, (w (flipS q) * A (flipS q)) • u (e (-diagLin d (launchPt q)))
          ∂launchVol =
      ∫ y in e '' ball (0 : E3) ρ, launchKernel d e ψz (fun q => w q * A q) y • u y :=
  integral_twoSheet_eq_launchKernel (A := fun q => w q * A q) hd he hJ hinv hψ (hw.mul hA) hu
    hpos hneg

/-- **W2, the system.** For `n` unknowns `u_j` with `6` components each, multipliers `w i j`
(SUV's `A^j_i` on the curve) and the `6 × 6` amplitudes `A k l` of `N`, component `(i, k)` of the
near part of `N_{J,F}` is `∑_{j, l} ∫ launchKernel (w i j · A k l) y • u_{j l}(y) dy`. -/
theorem integral_weighted_system_eq_kernel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) {e ψz : E3 → E3} {ρ : ℝ}
    (he : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ e w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, (fderiv ℝ e w).det ≠ 0)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψz (e w) = w) (hψ : Measurable ψz)
    {w : Fin n → Fin n → ℝ × ℝ × ℝ → ℝ} (hw : ∀ i j, Measurable (w i j))
    {A : Fin 6 → Fin 6 → ℝ × ℝ × ℝ → ℝ} (hA : ∀ k l, Measurable (A k l))
    {u : Fin n → Fin 6 → E3 → E} (hu : ∀ j l, StronglyMeasurable (u j l))
    (i : Fin n) (k : Fin 6)
    (hpos : ∀ j l, Integrable (fun q => (w i j q * A k l q) • u j l (curvePt d e q))
      (launchVol.restrict (nearDom d ρ)))
    (hneg : ∀ j l, Integrable (fun q => (w i j (flipS q) * A k l (flipS q)) •
      u j l (e (-diagLin d (launchPt q)))) (launchVol.restrict (nearDom d ρ))) :
    ∑ j, ∑ l, ((∫ q in nearDom d ρ, (w i j q * A k l q) • u j l (curvePt d e q) ∂launchVol) +
        ∫ q in nearDom d ρ, (w i j (flipS q) * A k l (flipS q)) •
          u j l (e (-diagLin d (launchPt q))) ∂launchVol) =
      ∑ j, ∑ l, ∫ y in e '' ball (0 : E3) ρ,
        launchKernel d e ψz (fun q => w i j q * A k l q) y • u j l y :=
  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    integral_weighted_twoSheet_eq_kernel hd he hJ hinv hψ (hw i j) (hA k l) (hu j l)
      (hpos j l) (hneg j l)

/-! ## Phase-space weights as multipliers (planner RULING 13) -/

/-- A phase-space weight `a : P → ℝ` read on the curve data `Zc z q ∈ P` of the launch `q` from
`z` (for SUV: `P = point × covector × exit time`, `Zc z q = (X, Ξ, τ)` of `γ_q(s)`).

Orientation (review point 1 of #1747): `Zc z q` must use the orientation of `q` itself. For the
second sheet `q₋` that is the velocity `-γ̇` and the forward exit time along it, so that the sheet
average `(w(q₊) + w(q₋))/2` of the frozen limit is SUV's sum over both orientations of the one
geodesic; the bound on `a` is then needed at `(y, ±ξ)`. -/
def phaseWeight {P : Type*} (a : P → ℝ) (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3) (q : ℝ × ℝ × ℝ) :
    ℝ := a (Zc z q)

theorem measurable_phaseWeight {P : Type*} [MeasurableSpace P] {a : P → ℝ} (ha : Measurable a)
    {Zc : E3 → ℝ × ℝ × ℝ → P} {z : E3} (hZ : Measurable (Zc z)) :
    Measurable (phaseWeight a Zc z) := ha.comp hZ

/-- The sup bound transfers: `|a - c| ≤ ε` on the phase space gives `|w - c| ≤ ε` for every
launch (SUV `lemma:A`: `c = -½`, `ε = C √δ`). -/
theorem abs_phaseWeight_sub_le {P : Type*} {a : P → ℝ} {c ε : ℝ} (ha : ∀ p, |a p - c| ≤ ε)
    (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3) (q : ℝ × ℝ × ℝ) : |phaseWeight a Zc z q - c| ≤ ε :=
  ha _

/-- The remainder bound on the support of the amplitude (review R1 of #1747): `|a - c| ≤ ε` is
needed only at the curve data of launches with `A q ≠ 0`. -/
theorem abs_launchKernel_phaseWeight_sub_le_supp {P : Type*} (d : Fin 3 → ℝ) (e ψz : E3 → E3)
    {a : P → ℝ} {c ε : ℝ} (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3) (A : ℝ × ℝ × ℝ → ℝ)
    (ha : ∀ q, A q ≠ 0 → |a (Zc z q) - c| ≤ ε) (y : E3) :
    |launchKernel d e ψz (fun q => (phaseWeight a Zc z q - c) * A q) y| ≤
      ε * launchKernel d e ψz (fun q => |A q|) y :=
  abs_launchKernel_mul_le_supp d e ψz A ha y

/-- The remainder of the split is small: with `|a - c| ≤ ε`, the kernel of `(w - c) · A` is at
most `ε` times the kernel of `|A|`. -/
theorem abs_launchKernel_phaseWeight_sub_le {P : Type*} (d : Fin 3 → ℝ) (e ψz : E3 → E3)
    {a : P → ℝ} {c ε : ℝ} (ha : ∀ p, |a p - c| ≤ ε) (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3)
    (A : ℝ × ℝ × ℝ → ℝ) (y : E3) :
    |launchKernel d e ψz (fun q => (phaseWeight a Zc z q - c) * A q) y| ≤
      ε * launchKernel d e ψz (fun q => |A q|) y :=
  abs_launchKernel_mul_le d e ψz A (fun q => abs_phaseWeight_sub_le ha Zc z q) y

/-! ## The frozen limit with a multiplier -/

/-- The frozen own-bend amplitude takes the same value on the two sheets: at the launch read off
`-v` with `s ↦ -s` it equals the value at the launch read off `v`. -/
theorem frozenAmp_flip (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6) {v : E3}
    (h : v 1 ^ 2 + v 2 ^ 2 ≠ 0) (s : ℝ) :
    frozenAmp F S χ a₁ a₂ b i j ((cylInv (-v)).1, (cylInv (-v)).2.1, -s) =
      frozenAmp F S χ a₁ a₂ b i j ((cylInv v).1, (cylInv v).2.1, s) := by
  have hn : (-v) 1 ^ 2 + (-v) 2 ^ 2 ≠ 0 := by simpa using h
  rw [frozenAmp_cylInv F S χ a₁ a₂ b i j hn, frozenAmp_cylInv F S χ a₁ a₂ b i j h, cylS_neg]
  have hL : cylL (-v) = -cylL v := by simp [cylL, cylS_neg, neg_div]
  have h1 : (-v) 1 / cylS v = -(v 1 / cylS v) := by simp [neg_div]
  have h2 : (-v) 2 / cylS v = -(v 2 / cylS v) := by simp [neg_div]
  rw [hL, h1, h2, bendForm_neg, ownBendWeight_neg, kernelTensorVec_neg]
  set κ := bendForm a₁ a₂ b (v 1 / cylS v) (v 2 / cylS v)
  have ht : -cylL v + 2 * κ * -s = -(cylL v + 2 * κ * s) := by ring
  rw [ht, kernelTensorVec_neg]
  have he : -F * (-cylL v * -s + κ * (-s) ^ 2) = -F * (cylL v * s + κ * s ^ 2) := by ring
  rw [he]

theorem frozen_dinv_one (v : E3) : diagLin (dinv fun _ => (1 : ℝ)) v = v := by
  ext k; simp [diagLin_apply, dinv]

/-- At the frozen model the two sheet amplitudes agree. -/
theorem frozenAmp_sheetNeg (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6) (z Δ : E3)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    frozenAmp F S χ a₁ a₂ b i j (sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) =
      frozenAmp F S χ a₁ a₂ b i j (sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) := by
  set v := frozenPsi a₁ a₂ b z (z + Δ) with hvdef
  obtain ⟨-, hv1, hv2⟩ := frozenPsi_apply a₁ a₂ b z Δ
  rw [← hvdef] at hv1 hv2
  have hvp : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by simpa [hv1, hv2] using hΔ
  have hpos : sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) =
      ((cylInv v).1, (cylInv v).2.1, (cylInv v).2.2) := by
    simp only [sheetPos, launchCoord, frozen_dinv_one, ← hvdef]
  have hneg : sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) =
      ((cylInv (-v)).1, (cylInv (-v)).2.1, -(cylInv v).2.2) := by
    simp only [sheetNeg, launchCoord, frozen_dinv_one, ← hvdef, flipS, cylInv, cylS_neg]
  rw [hpos, hneg, frozenAmp_flip F S χ a₁ a₂ b i j hvp]

/-- **Frozen limit with a multiplier (W2 check).** At the frozen model the kernel of
`w · frozenAmp` is exactly the sheet average of the multiplier times `frozenNormalKernel`. -/
theorem frozen_weighted_launchKernel_eq (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6)
    (w : ℝ × ℝ × ℝ → ℝ) (z Δ : E3) (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    launchKernel (fun _ => 1) (frozenExp a₁ a₂ b z) (frozenPsi a₁ a₂ b z)
        (fun q => w q * frozenAmp F S χ a₁ a₂ b i j q) (z + Δ) =
      (w (sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) +
          w (sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ))) / 2 *
        frozenNormalKernel F a₁ a₂ b S χ i j Δ := by
  rw [← frozen_launchKernel_eq F S χ a₁ a₂ b i j z Δ hΔ, launchKernel_mul_eq]
  have hs := frozenAmp_sheetNeg F S χ a₁ a₂ b i j z Δ hΔ
  simp only [launchKernel]
  rw [show launchCoord (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) =
      sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) from rfl,
    show flipS (launchCoord (fun _ => 1) (fun y => -frozenPsi a₁ a₂ b z y) (z + Δ)) =
      sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ) from rfl, hs]
  ring

/-- A sheet-even multiplier with value `c` (in particular a constant, e.g. SUV's leading
`A = -½δ`) freezes to exactly `c · frozenNormalKernel`. -/
theorem frozen_weighted_const (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6)
    (w : ℝ × ℝ × ℝ → ℝ) (c : ℝ) (z Δ : E3) (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hp : w (sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) = c)
    (hn : w (sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) = c) :
    launchKernel (fun _ => 1) (frozenExp a₁ a₂ b z) (frozenPsi a₁ a₂ b z)
        (fun q => w q * frozenAmp F S χ a₁ a₂ b i j q) (z + Δ) =
      c * frozenNormalKernel F a₁ a₂ b S χ i j Δ := by
  rw [frozen_weighted_launchKernel_eq F S χ a₁ a₂ b i j w z Δ hΔ, hp, hn]; ring

/-- Control: a sheet-odd multiplier (`w(q₋) = -w(q₊)`) kills the frozen kernel, so a multiplier
that is not read with the sheet orientation does not freeze to a multiple of the model. -/
theorem frozen_weighted_odd (F S : ℝ) (χ : ℝ → ℝ) (a₁ a₂ b : ℝ) (i j : Fin 6)
    (w : ℝ × ℝ × ℝ → ℝ) (z Δ : E3) (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hodd : w (sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) =
      -w (sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ))) :
    launchKernel (fun _ => 1) (frozenExp a₁ a₂ b z) (frozenPsi a₁ a₂ b z)
        (fun q => w q * frozenAmp F S χ a₁ a₂ b i j q) (z + Δ) = 0 := by
  rw [frozen_weighted_launchKernel_eq F S χ a₁ a₂ b i j w z Δ hΔ, hodd]; ring

/-- The sheet sign `s ↦ sign s` is sheet-odd at every off-axis frozen point. -/
theorem sign_sheet_odd (a₁ a₂ b : ℝ) (z Δ : E3) (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    (fun q : ℝ × ℝ × ℝ => Real.sign q.2.2)
        (sheetNeg (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) =
      -(fun q : ℝ × ℝ × ℝ => Real.sign q.2.2)
        (sheetPos (fun _ => 1) (frozenPsi a₁ a₂ b z) (z + Δ)) := by
  set v := frozenPsi a₁ a₂ b z (z + Δ) with hvdef
  obtain ⟨-, hv1, hv2⟩ := frozenPsi_apply a₁ a₂ b z Δ
  rw [← hvdef] at hv1 hv2
  have hvp : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by simpa [hv1, hv2] using hΔ
  have hS : 0 < cylS v := cylS_pos hvp
  simp only [sheetNeg, sheetPos, launchCoord, frozen_dinv_one, ← hvdef, flipS, cylInv,
    cylS_neg, Real.sign_of_pos hS, Real.sign_of_neg (neg_neg_of_pos hS)]

/-! ## Statement check for `I ∘ dˢ`: weighted integration by parts along the whole curve -/

/-- Along a geodesic, `dˢ v (γ', γ') = φ'` with `φ(t) = v(γ t)(γ' t)`. **Weighted IBP**: for a
`C¹` weight `a` (cutoffs included) and `φ` vanishing at both ends of the curve,
`∫ a φ' = -∫ a' φ` (SUV `eq:weighted-IBP`: `Ĩ dˢ ≠ 0`, but it is a transform of order one less). -/
theorem weighted_ibp {a a' φ φ' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : ∀ t ∈ uIcc t₀ t₁, HasDerivAt a (a' t) t)
    (hφ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt φ (φ' t) t)
    (ha' : IntervalIntegrable a' volume t₀ t₁) (hφ' : IntervalIntegrable φ' volume t₀ t₁)
    (h₀ : φ t₀ = 0) (h₁ : φ t₁ = 0) :
    ∫ t in t₀..t₁, a t * φ' t = -∫ t in t₀..t₁, a' t * φ t := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul ha hφ ha' hφ', h₀, h₁]
  ring

/-- Control: the uncut curve `[0, 2]`, `a = 1`, `φ(t) = t (2 - t)`: both sides are `0`. -/
theorem uncut_ibp_control : ∫ t in (0 : ℝ)..2, (1 : ℝ) * (2 - 2 * t) = 0 := by
  simp only [one_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => 2 * t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp; norm_num

/-- **Control: a region indicator breaks `I ∘ dˢ = 0`.** Cut the same curve to the region
`[0, 1]` (where `φ(1) = 1 ≠ 0`): the cut transform of `dˢ v` is `1`, while `-∫ a' φ = 0`. -/
theorem cut_breaks_ibp :
    ∫ t in (0 : ℝ)..1, (1 : ℝ) * (2 - 2 * t) = 1 ∧
      -∫ t in (0 : ℝ)..1, (0 : ℝ) * (t * (2 - t)) = 0 := by
  refine ⟨?_, by simp⟩
  simp only [one_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => 2 * t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp; norm_num

end MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D
