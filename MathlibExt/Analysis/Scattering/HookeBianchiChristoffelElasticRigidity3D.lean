/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D

/-!
# Exact 3D `21 = 15 ⊕ 6` Algebraic Bianchi–Christoffel Hooke Elasticity Decomposition, Cauchy
  Symmetry Defect Formula & Full 21-Moduli Anisotropic Seismic Disjoint-Patch Rigidity (Rung 15)

This module establishes **Rung 15** of the `BDRY-RIGIDITY-3D-PARTIAL` flagship program, extending
our 14-module Riemannian / Finsler / stationary-Lorentzian boundary rigidity stack to **full
21-component 3D triclinic anisotropic Hooke elasticity** `C : HookeField3D`
(`C_{ijkl} = C_{jikl} = C_{ijlk} = C_{klij}`):

1. **Exact 3D `21 = 15 ⊕ 6` Bianchi–Levi-Civita–Christoffel Stiffness Decomposition & Sharp
   Two-Sided Frobenius Norm Identity (`Section 1`):**
   - `IsHookeTensorPt3D`, `symHooke4Pt3D` (`S⁴(C)_{ijkl} = (C_{ijkl} + C_{iklj} + C_{iljk}) / 3`,
     15 totally symmetric longitudinal qP components), and `skewHooke4Pt3D`
     (`W(C) = C - S⁴(C)`, 6 non-Cauchy shear-coupling components).
   - `christoffelMatPt3D` (`Γ_C(θ)_{ik} = ∑_{j, l} C_{ijkl} θ_j θ_l`),
     `christoffelTracePt3D` (`K(C)_{jl} = ∑_i C_{ijil}`), and `dilatationTracePt3D`
     (`D(C)_{jl} = ∑_i C_{iijl}`), proving `trace (Γ_C(θ)) = θ^T K(C) θ` and
     `K(W(C)) = (K(C) - D(C)) / 3` (characterizing the classical **Cauchy crystal relations**
     `C = S⁴(C) ↔ K(C) = D(C)`!).
   - `hooke_sym4_skew4_frobenius_orthogonality_3D`: exact 81-component pointwise Frobenius
     Pythagorean split `‖C‖²_F = ‖S⁴(C)‖²_F + ‖W(C)‖²_F`.
   - `skewHooke4_eq_leviCivita_christoffelTrace_3D`: **Closed-form 3D Levi-Civita algebraic
     reconstruction** proving that in dimension `d = 3`, all 81 entries of `W(C) = C - S⁴(C)` are
     uniquely and explicitly reconstructed from its `3 × 3` Christoffel trace `K(W)` via
     `M_{mn} = (1 / 2) (tr K(W)) δ_{mn} - K(W)_{mn}` and
     `W_{ijkl} = -∑_{m, n} (ε_{ikm} ε_{jln} + ε_{jkm} ε_{iln}) M_{mn}`!
   - `skewHooke4_frobenius_sq_eq_christoffelTrace_3D`: **Exact quadratic Frobenius identity**
     `∑_{i,j,k,l} W_{ijkl}² = 12 ∑_{j,l} K(W)_{jl}² - 3 (∑_j K(W)_{jj})²`, yielding the sharp
     attained two-sided bounds `3 ‖K(W)‖²_F ≤ ‖W‖²_F ≤ 12 ‖K(W)‖²_F`!

2. **Full 21-Moduli 3D Anisotropic Elastic Disjoint-Patch & Finite-Sensor-Array Recovery
   (`Section 2`):**
   - `isotropic_lame_dual_wave_discrete_array_disjoint_patch_log_stability_3D`: zero-gauge joint
     P-wave + S-wave (`c_P² = λ + 2 μ`, `c_S² = μ`) finite-sensor-array disjoint-patch
     squared-logarithmic stability for both Lamé moduli `(dLam, dMu)` simultaneously, plus the
     sharp single-mode P-only and S-only invisibility obstructions!
   - `hookeField_L2_le_symHooke4_and_christoffelTrace_L2_3D` &
     `full_21moduli_hooke_disjoint_patch_exact_uniqueness_3D`: **Full 21-component (`81`-entry)
     global `L²(ℝ³)` decomposition bound & disjoint-patch exact uniqueness** combining longitudinal
     4-tensor `S⁴(C)` with `κ`-harmonic (`κ ≠ 1`) Christoffel polarization-trace `K(C)` data!

3. **Non-Vacuous 6-Parameter Non-Cauchy Transverse-Traceless Hooke Witness (`Section 3`):**
   - `concrete_non_cauchy_transverse_traceless_hooke_witness_3D`: constructs a smooth compactly
     supported non-zero Hooke stiffness field `W_wit` whose longitudinal quartic form
     `longitudinalQuarticPt3D (W_wit z) θ ≡ 0` vanishes in **all** directions `θ ∈ ℝ³`, while its
     Christoffel trace is `κ`-harmonic for every `κ ∈ ℝ` and attains the sharp upper Frobenius
     ratio `‖W_wit‖²_F = 12 ‖K(W_wit)‖²_F`!
-/

@[expose] public section

open MeasureTheory Metric Set Real Matrix Filter
open scoped BigOperators RealInnerProductSpace Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
open MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D

namespace MathlibExt.Analysis.Scattering.HookeBianchiChristoffelElasticRigidity3D

/-! ## Section 1: Exact 3D `21 = 15 ⊕ 6` Algebraic Bianchi–Levi-Civita–Christoffel Decomposition &
    Sharp Two-Sided Frobenius Norm Identity -/

/-- Pointwise 4th-order tensor `(Fin 3)⁴ → ℝ` in `ℝ³` (`81` entries). -/
abbrev Tensor4Pt3D : Type := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Spatially varying 4th-order elasticity tensor field on `ℝ³`. -/
abbrev HookeField3D : Type := R3 → Tensor4Pt3D

/-- Minor and major Hooke elasticity symmetries (`21` independent degrees of freedom in `ℝ³`):
`C i j k l = C j i k l`, `C i j k l = C i j l k`, and `C i j k l = C k l i j`. -/
def IsHookeTensorPt3D (C : Tensor4Pt3D) : Prop :=
  (∀ i j k l : Fin 3, C j i k l = C i j k l) ∧
  (∀ i j k l : Fin 3, C i j l k = C i j k l) ∧
  (∀ i j k l : Fin 3, C k l i j = C i j k l)

/-- 3D Levi-Civita alternating symbol `ε_{a b c} ∈ {-1, 0, 1}` on `Fin 3`. -/
def leviCivita3D (a b c : Fin 3) : ℝ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Total 4-index symmetrization `S⁴(C)_{ijkl} = (C_{ijkl} + C_{iklj} + C_{iljk}) / 3`
(`15` independent degrees of freedom for a Hooke tensor in `ℝ³`). -/
noncomputable def symHooke4Pt3D (C : Tensor4Pt3D) : Tensor4Pt3D :=
  fun i j k l => (C i j k l + C i k l j + C i l j k) / 3

/-- Non-Cauchy 6-component skew-Hooke complement `W(C) = C - S⁴(C)`. -/
noncomputable def skewHooke4Pt3D (C : Tensor4Pt3D) : Tensor4Pt3D :=
  fun i j k l => C i j k l - symHooke4Pt3D C i j k l

/-- Christoffel `3 × 3` acoustic matrix `Γ_C(θ)_{ik} = ∑_{j, l} C_{ijkl} θ_j θ_l`. -/
def christoffelMatPt3D (C : Tensor4Pt3D) (θ : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => ∑ j : Fin 3, ∑ l : Fin 3, C i j k l * θ j * θ l

/-- Longitudinal qP-wave directional quartic form `Q_C(θ) = ∑_{i,j,k,l} C_{ijkl} θ_i θ_j θ_k θ_l`.
-/
def longitudinalQuarticPt3D (C : Tensor4Pt3D) (θ : R3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * θ i * θ j * θ k * θ l

/-- Christoffel trace symmetric `3 × 3` matrix `K(C)_{jl} = ∑_i C_{ijil}` (governing the sum of
all three squared polarization wave speeds `tr Γ_C(θ) = θ^T K(C) θ`). -/
def christoffelTracePt3D (C : Tensor4Pt3D) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j l => ∑ i : Fin 3, C i j i l

/-- Dilatation / bulk-coupling symmetric `3 × 3` matrix `D(C)_{jl} = ∑_i C_{iijl}`. -/
def dilatationTracePt3D (C : Tensor4Pt3D) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j l => ∑ i : Fin 3, C i i j l

/-- Closed-form 3D Levi-Civita–Bianchi reconstruction operator mapping a `3 × 3` symmetric trace
matrix `K` to its unique 6-parameter skew-Hooke 4-tensor via
`M_{mn} = (1 / 2) (tr K) δ_{mn} - K_{mn}` and
`W_{ijkl} = -∑_{m, n} (ε_{ikm} ε_{jln} + ε_{jkm} ε_{iln}) M_{mn}`! -/
noncomputable def reconstructSkewHooke4Pt3D (K : Matrix (Fin 3) (Fin 3) ℝ) : Tensor4Pt3D :=
  let trK := K 0 0 + K 1 1 + K 2 2
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    fun m n => (if m = n then trK / 2 else 0) - K m n
  fun i j k l =>
    -(∑ m : Fin 3, ∑ n : Fin 3,
        (leviCivita3D i k m * leviCivita3D j l n +
          leviCivita3D j k m * leviCivita3D i l n) * M m n)

/-! ### Internal Zero-`match` Finite Tensor Evaluators -/

private lemma fin3_num_cases {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro i
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma lc_000 : leviCivita3D 0 0 0 = 0 := rfl
private lemma lc_001 : leviCivita3D 0 0 1 = 0 := rfl
private lemma lc_002 : leviCivita3D 0 0 2 = 0 := rfl
private lemma lc_010 : leviCivita3D 0 1 0 = 0 := rfl
private lemma lc_011 : leviCivita3D 0 1 1 = 0 := rfl
private lemma lc_012 : leviCivita3D 0 1 2 = 1 := rfl
private lemma lc_020 : leviCivita3D 0 2 0 = 0 := rfl
private lemma lc_021 : leviCivita3D 0 2 1 = -1 := rfl
private lemma lc_022 : leviCivita3D 0 2 2 = 0 := rfl
private lemma lc_100 : leviCivita3D 1 0 0 = 0 := rfl
private lemma lc_101 : leviCivita3D 1 0 1 = 0 := rfl
private lemma lc_102 : leviCivita3D 1 0 2 = -1 := rfl
private lemma lc_110 : leviCivita3D 1 1 0 = 0 := rfl
private lemma lc_111 : leviCivita3D 1 1 1 = 0 := rfl
private lemma lc_112 : leviCivita3D 1 1 2 = 0 := rfl
private lemma lc_120 : leviCivita3D 1 2 0 = 1 := rfl
private lemma lc_121 : leviCivita3D 1 2 1 = 0 := rfl
private lemma lc_122 : leviCivita3D 1 2 2 = 0 := rfl
private lemma lc_200 : leviCivita3D 2 0 0 = 0 := rfl
private lemma lc_201 : leviCivita3D 2 0 1 = 1 := rfl
private lemma lc_202 : leviCivita3D 2 0 2 = 0 := rfl
private lemma lc_210 : leviCivita3D 2 1 0 = -1 := rfl
private lemma lc_211 : leviCivita3D 2 1 1 = 0 := rfl
private lemma lc_212 : leviCivita3D 2 1 2 = 0 := rfl
private lemma lc_220 : leviCivita3D 2 2 0 = 0 := rfl
private lemma lc_221 : leviCivita3D 2 2 1 = 0 := rfl
private lemma lc_222 : leviCivita3D 2 2 2 = 0 := rfl

@[simp] private lemma rs_0000 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 0 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_0001 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 0 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0002 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 0 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0010 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 1 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0011 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 1 1 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_0012 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 1 2 =
      2 * (-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0020 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 2 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0021 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 2 1 =
      2 * (-K 1 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0022 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 0 2 2 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_020, lc_021, lc_022, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_0100 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 0 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_100, lc_101, lc_102, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0101 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 0 1 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_100,
    lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0102 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 0 2 =
      -(-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_100,
    lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0110 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 1 0 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_100,
    lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0111 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 1 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_110, lc_111, lc_112, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0112 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 1 2 =
      -(-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_110,
    lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0120 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 2 0 =
      -(-K 1 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_100,
    lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0121 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 2 1 =
      -(-K 0 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_110,
    lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0122 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 1 2 2 =
      (-K 0 1) + (-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_020, lc_021, lc_022, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0200 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 0 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_200, lc_201, lc_202, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0201 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 0 1 =
      -(-K 1 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0202 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 0 2 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0210 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 1 0 =
      -(-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0211 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 1 1 =
      (-K 0 2) + (-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0212 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 1 2 =
      -(-K 0 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0220 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 2 0 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0221 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 2 1 =
      -(-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_0222 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 0 2 2 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_020, lc_021, lc_022, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1000 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 0 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_100, lc_101, lc_102, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1001 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 0 1 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_100,
    lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1002 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 0 2 =
      -(-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_100,
    lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1010 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 1 0 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_100,
    lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1011 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 1 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_110, lc_111, lc_112, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1012 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 1 2 =
      -(-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_110,
    lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1020 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 2 0 =
      -(-K 1 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_100,
    lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1021 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 2 1 =
      -(-K 0 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_110,
    lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1022 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 0 2 2 =
      (-K 0 1) + (-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_020, lc_021, lc_022, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1100 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 0 0 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 2 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_1101 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 0 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1102 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 0 2 =
      2 * (-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1110 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 1 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1111 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 1 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_1112 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 1 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1120 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 2 0 =
      2 * (-K 0 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1121 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 2 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1122 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 1 2 2 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_120, lc_121, lc_122, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_1200 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 0 0 =
      (-K 1 2) + (-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_200, lc_201, lc_202, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1201 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 0 1 =
      -(-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1202 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 0 2 =
      -(-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1210 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 1 0 =
      -(-K 0 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1211 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 1 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1212 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 1 2 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1220 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 2 0 =
      -(-K 0 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1221 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 2 1 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_1222 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 1 2 2 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_120, lc_121, lc_122, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2000 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 0 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_200, lc_201, lc_202, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2001 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 0 1 =
      -(-K 1 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2002 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 0 2 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2010 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 1 0 =
      -(-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_010, lc_011, lc_012, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2011 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 1 1 =
      (-K 0 2) + (-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2012 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 1 2 =
      -(-K 0 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2020 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 2 0 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_000, lc_001, lc_002, lc_020, lc_021, lc_022, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2021 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 2 1 =
      -(-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_010, lc_011, lc_012, lc_020, lc_021, lc_022, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2022 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 0 2 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_020, lc_021, lc_022, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2100 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 0 0 =
      (-K 1 2) + (-K 2 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_200, lc_201, lc_202, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2101 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 0 1 =
      -(-K 2 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2102 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 0 2 =
      -(-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2110 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 1 0 =
      -(-K 0 2) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_110, lc_111, lc_112, lc_200,
    lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2111 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 1 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2112 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 1 2 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2120 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 2 0 =
      -(-K 0 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_100, lc_101, lc_102, lc_120, lc_121, lc_122, lc_200,
    lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2121 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 2 1 =
      ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_110, lc_111, lc_112, lc_120, lc_121, lc_122, lc_210,
    lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2122 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 1 2 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_120, lc_121, lc_122, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2200 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 0 0 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 1 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_200, lc_201, lc_202, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_2201 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 0 1 =
      2 * (-K 1 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_200, lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2202 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 0 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_200, lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2210 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 1 0 =
      2 * (-K 0 1) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_200, lc_201, lc_202, lc_210, lc_211, lc_212, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2211 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 1 1 =
      -2 * ((K 0 0 + K 1 1 + K 2 2) / 2 - K 0 0) := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_210, lc_211, lc_212, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

@[simp] private lemma rs_2212 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 1 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_210, lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2220 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 2 0 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_200, lc_201, lc_202, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2221 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 2 1 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_210, lc_211, lc_212, lc_220, lc_221, lc_222, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  ring

@[simp] private lemma rs_2222 (K : Matrix (Fin 3) (Fin 3) ℝ) :
    reconstructSkewHooke4Pt3D K 2 2 2 2 =
      0 := by
  unfold reconstructSkewHooke4Pt3D
  simp only [Fin.sum_univ_three, lc_220, lc_221, lc_222, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

/-- **Polarization-Summed Christoffel Trace Identity (`tr Γ_C(θ) = θ^T K(C) θ`):**
For every 4-tensor `C` and propagation vector `θ ∈ ℝ³`, the trace of the `3 × 3` Christoffel
acoustic matrix equals the quadratic form of `christoffelTracePt3D C`! -/
theorem trace_christoffelMatPt3D_eq_quad (C : Tensor4Pt3D) (θ : R3) :
    Matrix.trace (christoffelMatPt3D C θ) =
      dotProduct θ.ofLp ((christoffelTracePt3D C).mulVec θ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag, christoffelMatPt3D, christoffelTracePt3D,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **Pure Skew-Hooke Longitudinal Invisibility (`Q_{W(C)}(θ) = 0` & `Q_C(θ) = Q_{S⁴(C)}(θ)`):**
For every tensor `C` and every direction `θ ∈ ℝ³`, `skewHooke4Pt3D C` contributes **identically
zero** to the longitudinal quartic form `longitudinalQuarticPt3D`! -/
theorem longitudinalQuarticPt3D_skewHooke4_eq_zero (C : Tensor4Pt3D) (θ : R3) :
    longitudinalQuarticPt3D (skewHooke4Pt3D C) θ = 0 ∧
    longitudinalQuarticPt3D C θ = longitudinalQuarticPt3D (symHooke4Pt3D C) θ := by
  simp only [longitudinalQuarticPt3D, skewHooke4Pt3D, symHooke4Pt3D, Fin.sum_univ_three]
  constructor <;> ring

private lemma sum3_cyclic_shift (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g k l j) =
      ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g j k l := by
  calc (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g k l j)
      = ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, g k l j := Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, g k l j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Pointwise 81-Component Frobenius Orthogonality & Pythagoras (`21 = 15 ⊕ 6`):**
For every Hooke tensor `C` (`IsHookeTensorPt3D C`), `S⁴(C)` and `W(C) = C - S⁴(C)` are strictly
Frobenius-orthogonal across all `3⁴ = 81` components:
`∑_{i,j,k,l} S⁴(C)_{ijkl} W(C)_{ijkl} = 0` and `‖C‖²_F = ‖S⁴(C)‖²_F + ‖W(C)‖²_F`! -/
theorem hooke_sym4_skew4_frobenius_orthogonality_3D {C : Tensor4Pt3D}
    (hC : IsHookeTensorPt3D C) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      symHooke4Pt3D C i j k l * skewHooke4Pt3D C i j k l) = 0 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (C i j k l) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (symHooke4Pt3D C i j k l) ^ 2) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (skewHooke4Pt3D C i j k l) ^ 2 := by
  have _ := hC.1
  have horth_row : ∀ i : Fin 3,
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        symHooke4Pt3D C i j k l * skewHooke4Pt3D C i j k l) = 0 := fun i => by
    let g : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun j k l => symHooke4Pt3D C i j k l * skewHooke4Pt3D C i j k l
    have hs1 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g k l j) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g j k l := sum3_cyclic_shift g
    have hs2 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g l j k) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g j k l := by
      calc (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g l j k)
          = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g k l j :=
            sum3_cyclic_shift (fun a b c => g b c a)
        _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g j k l := hs1
    have hpt : ∀ j k l : Fin 3, g j k l + g k l j + g l j k = 0 := fun j k l => by
      dsimp only [g]
      unfold skewHooke4Pt3D symHooke4Pt3D
      ring
    have hsum3 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (g j k l + g k l j + g l j k)) = 0 := by
      simp_rw [hpt, Finset.sum_const_zero]
    simp only [Finset.sum_add_distrib] at hsum3
    rw [hs1, hs2] at hsum3
    change ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g j k l = 0
    linarith
  have horth : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      symHooke4Pt3D C i j k l * skewHooke4Pt3D C i j k l) = 0 := by
    simp_rw [horth_row, Finset.sum_const_zero]
  refine ⟨horth, ?_⟩
  have hsq : ∀ i j k l : Fin 3,
      (C i j k l) ^ 2 = (symHooke4Pt3D C i j k l) ^ 2 +
        2 * (symHooke4Pt3D C i j k l * skewHooke4Pt3D C i j k l) +
        (skewHooke4Pt3D C i j k l) ^ 2 := fun i j k l => by
    unfold skewHooke4Pt3D; ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth]
  ring

/-- **Cauchy-Relation Defect Formula (`K(W(C)) = (K(C) - D(C)) / 3`):**
For every Hooke tensor `C`, the Christoffel trace of its non-Cauchy skew part `W(C) = C - S⁴(C)`
equals one-third the difference between the Christoffel trace `K(C)` and dilatation trace `D(C)`! -/
theorem christoffelTrace_skewHooke4_eq_sub_dilatation_3D {C : Tensor4Pt3D}
    (hC : IsHookeTensorPt3D C) (j l : Fin 3) :
    christoffelTracePt3D (skewHooke4Pt3D C) j l =
      (christoffelTracePt3D C j l - dilatationTracePt3D C j l) / 3 := by
  rcases hC with ⟨_h1, h2, h3⟩
  simp only [christoffelTracePt3D, dilatationTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
    Fin.sum_univ_three]
  have ha0 : C 0 l j 0 = C 0 j 0 l := by rw [h2 0 l 0 j, h3 0 j 0 l]
  have ha1 : C 1 l j 1 = C 1 j 1 l := by rw [h2 1 l 1 j, h3 1 j 1 l]
  have ha2 : C 2 l j 2 = C 2 j 2 l := by rw [h2 2 l 2 j, h3 2 j 2 l]
  have hb0 : C 0 0 l j = C 0 0 j l := h2 0 0 j l
  have hb1 : C 1 1 l j = C 1 1 j l := h2 1 1 j l
  have hb2 : C 2 2 l j = C 2 2 j l := h2 2 2 j l
  rw [ha0, ha1, ha2, hb0, hb1, hb2]
  ring

private lemma skew_lc_00 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 0 0 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 0 0 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0000, skewHooke4Pt3D, symHooke4Pt3D]
      ring
    · simp only [rs_0001, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      ring
    · simp only [rs_0002, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0010, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      ring
    · simp only [rs_0011, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_0012, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0020, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      ring
    · simp only [rs_0021, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_0022, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring

private lemma skew_lc_01 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 0 1 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 0 1 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0100, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      ring
    · simp only [rs_0101, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_0102, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0110, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_0111, skewHooke4Pt3D, symHooke4Pt3D]
      ring
    · simp only [rs_0112, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 1 2 1 = C 0 1 1 2 from
        hC.2.1 0 1 1 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0120, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_0121, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 1 2 1 = C 0 1 1 2 from
        hC.2.1 0 1 1 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_0122, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 0 2 2 1 = C 0 2 1 2 from
        hC.2.1 0 2 1 2)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring

private lemma skew_lc_02 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 0 2 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 0 2 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0200, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      ring
    · simp only [rs_0201, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_0202, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0210, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_0211, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 1 2 1 = C 0 1 1 2 from
        hC.2.1 0 1 1 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_0212, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 0 2 2 1 = C 0 2 1 2 from
        hC.2.1 0 2 1 2)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_0220, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_0221, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 0 2 2 1 = C 0 2 1 2 from
        hC.2.1 0 2 1 2)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      ring
    · simp only [rs_0222, skewHooke4Pt3D, symHooke4Pt3D]
      ring

private lemma skew_lc_10 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 1 0 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 1 0 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1000, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 0 0 0 = C 0 0 0 1 from
        (hC.1 0 1 0 0).trans (hC.2.2 0 0 0 1))]
      ring
    · simp only [rs_1001, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_1002, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 1 0 0 2 = C 0 1 0 2 from
        hC.1 0 1 0 2)]
      rw [(show C 1 0 2 0 = C 0 1 0 2 from
        (hC.1 0 1 2 0).trans (hC.2.1 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 0 0 = C 0 0 1 2 from
        hC.2.2 0 0 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1010, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_1011, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      ring
    · simp only [rs_1012, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1020, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 0 0 2 = C 0 1 0 2 from
        hC.1 0 1 0 2)]
      rw [(show C 1 0 2 0 = C 0 1 0 2 from
        (hC.1 0 1 2 0).trans (hC.2.1 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 0 0 = C 0 0 1 2 from
        hC.2.2 0 0 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_1021, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_1022, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 0 2 2 = C 0 1 2 2 from
        hC.1 0 1 2 2)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 1 2 0 2 = C 0 2 1 2 from
        hC.2.2 0 2 1 2)]
      rw [(show C 1 2 2 0 = C 0 2 1 2 from
        (hC.2.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring

private lemma skew_lc_11 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 1 1 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 1 1 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1100, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_1101, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      ring
    · simp only [rs_1102, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1110, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      ring
    · simp only [rs_1111, skewHooke4Pt3D, symHooke4Pt3D]
      ring
    · simp only [rs_1112, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1120, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_1121, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      ring
    · simp only [rs_1122, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring

private lemma skew_lc_12 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 1 2 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 1 2 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1200, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 0 0 2 = C 0 1 0 2 from
        hC.1 0 1 0 2)]
      rw [(show C 1 0 2 0 = C 0 1 0 2 from
        (hC.1 0 1 2 0).trans (hC.2.1 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 0 0 = C 0 0 1 2 from
        hC.2.2 0 0 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_1201, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_1202, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 0 2 2 = C 0 1 2 2 from
        hC.1 0 1 2 2)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 1 2 0 2 = C 0 2 1 2 from
        hC.2.2 0 2 1 2)]
      rw [(show C 1 2 2 0 = C 0 2 1 2 from
        (hC.2.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1210, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_1211, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      ring
    · simp only [rs_1212, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_1220, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 0 2 2 = C 0 1 2 2 from
        hC.1 0 1 2 2)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 1 2 0 2 = C 0 2 1 2 from
        hC.2.2 0 2 1 2)]
      rw [(show C 1 2 2 0 = C 0 2 1 2 from
        (hC.2.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
    · simp only [rs_1221, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_1222, skewHooke4Pt3D, symHooke4Pt3D]
      ring

private lemma skew_lc_20 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 2 0 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 2 0 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2000, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 0 0 0 = C 0 0 0 2 from
        (hC.1 0 2 0 0).trans (hC.2.2 0 0 0 2))]
      ring
    · simp only [rs_2001, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 0 0 1 = C 0 1 0 2 from
        (hC.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 0 1 0 = C 0 1 0 2 from
        ((hC.1 0 2 1 0).trans (hC.2.1 0 2 0 1)).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 1 0 0 = C 0 0 1 2 from
        (hC.1 1 2 0 0).trans (hC.2.2 0 0 1 2))]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_2002, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2010, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 0 0 1 = C 0 1 0 2 from
        (hC.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 0 1 0 = C 0 1 0 2 from
        ((hC.1 0 2 1 0).trans (hC.2.1 0 2 0 1)).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 1 0 0 = C 0 0 1 2 from
        (hC.1 1 2 0 0).trans (hC.2.2 0 0 1 2))]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_2011, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 1 1 = C 0 2 1 1 from
        hC.1 0 2 1 1)]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 1 0 1 = C 0 1 1 2 from
        (hC.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 1 1 0 = C 0 1 1 2 from
        ((hC.1 1 2 1 0).trans (hC.2.1 1 2 0 1)).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_2012, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2020, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_2021, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
    · simp only [rs_2022, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring

private lemma skew_lc_21 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 2 1 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 2 1 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2100, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 1 = C 0 0 1 2 from
        hC.2.1 0 0 1 2)]
      rw [(show C 0 1 2 0 = C 0 1 0 2 from
        hC.2.1 0 1 0 2)]
      rw [(show C 0 2 0 1 = C 0 1 0 2 from
        hC.2.2 0 1 0 2)]
      rw [(show C 0 2 1 0 = C 0 1 0 2 from
        (hC.2.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 1 1 2 1 = C 1 1 1 2 from
        hC.2.1 1 1 1 2)]
      rw [(show C 1 2 1 1 = C 1 1 1 2 from
        hC.2.2 1 1 1 2)]
      rw [(show C 2 0 0 1 = C 0 1 0 2 from
        (hC.1 0 2 0 1).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 0 1 0 = C 0 1 0 2 from
        ((hC.1 0 2 1 0).trans (hC.2.1 0 2 0 1)).trans (hC.2.2 0 1 0 2))]
      rw [(show C 2 1 0 0 = C 0 0 1 2 from
        (hC.1 1 2 0 0).trans (hC.2.2 0 0 1 2))]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_2101, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 2 1 = C 0 1 1 2 from
        (hC.1 0 1 2 1).trans (hC.2.1 0 1 1 2))]
      rw [(show C 1 1 0 2 = C 0 2 1 1 from
        hC.2.2 0 2 1 1)]
      rw [(show C 1 2 1 0 = C 0 1 1 2 from
        (hC.2.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 0 1 1 = C 0 2 1 1 from
        hC.1 0 2 1 1)]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 1 0 1 = C 0 1 1 2 from
        (hC.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 1 1 0 = C 0 1 1 2 from
        ((hC.1 1 2 1 0).trans (hC.2.1 1 2 0 1)).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_2102, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2110, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 2 0 = C 0 0 0 2 from
        hC.2.1 0 0 0 2)]
      rw [(show C 0 2 0 0 = C 0 0 0 2 from
        hC.2.2 0 0 0 2)]
      rw [(show C 1 0 1 2 = C 0 1 1 2 from
        hC.1 0 1 1 2)]
      rw [(show C 1 1 2 0 = C 0 2 1 1 from
        (hC.2.1 1 1 0 2).trans (hC.2.2 0 2 1 1))]
      rw [(show C 1 2 0 1 = C 0 1 1 2 from
        hC.2.2 0 1 1 2)]
      rw [(show C 2 0 1 1 = C 0 2 1 1 from
        hC.1 0 2 1 1)]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 1 0 1 = C 0 1 1 2 from
        (hC.1 1 2 0 1).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 1 1 0 = C 0 1 1 2 from
        ((hC.1 1 2 1 0).trans (hC.2.1 1 2 0 1)).trans (hC.2.2 0 1 1 2))]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_2111, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 1 1 1 = C 1 1 1 2 from
        (hC.1 1 2 1 1).trans (hC.2.2 1 1 1 2))]
      ring
    · simp only [rs_2112, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2120, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
    · simp only [rs_2121, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_2122, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring

private lemma skew_lc_22 {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    ∀ k l : Fin 3, skewHooke4Pt3D C 2 2 k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) 2 2 k l := by
  refine fin3_num_cases ?_ ?_ ?_
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2200, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_2201, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 1 2 = C 0 2 1 2 from
        hC.1 0 2 1 2)]
      rw [(show C 2 1 2 0 = C 0 2 1 2 from
        ((hC.1 1 2 2 0).trans (hC.2.1 1 2 0 2)).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 0 1 = C 0 1 2 2 from
        hC.2.2 0 1 2 2)]
      ring
    · simp only [rs_2202, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2210, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 0 1 0 = C 0 0 0 1 from
        hC.2.1 0 0 0 1)]
      rw [(show C 0 1 0 0 = C 0 0 0 1 from
        hC.2.2 0 0 0 1)]
      rw [(show C 1 0 1 1 = C 0 1 1 1 from
        hC.1 0 1 1 1)]
      rw [(show C 1 1 0 1 = C 0 1 1 1 from
        hC.2.2 0 1 1 1)]
      rw [(show C 1 1 1 0 = C 0 1 1 1 from
        (hC.2.1 1 1 0 1).trans (hC.2.2 0 1 1 1))]
      rw [(show C 2 0 2 1 = C 0 2 1 2 from
        (hC.1 0 2 2 1).trans (hC.2.1 0 2 1 2))]
      rw [(show C 2 1 0 2 = C 0 2 1 2 from
        (hC.1 1 2 0 2).trans (hC.2.2 0 2 1 2))]
      rw [(show C 2 2 1 0 = C 0 1 2 2 from
        (hC.2.1 2 2 0 1).trans (hC.2.2 0 1 2 2))]
      ring
    · simp only [rs_2211, christoffelTracePt3D, skewHooke4Pt3D, symHooke4Pt3D,
        Fin.sum_univ_three]
      rw [(show C 0 1 1 0 = C 0 1 0 1 from
        hC.2.1 0 1 0 1)]
      rw [(show C 0 2 2 0 = C 0 2 0 2 from
        hC.2.1 0 2 0 2)]
      rw [(show C 1 0 0 1 = C 0 1 0 1 from
        hC.1 0 1 0 1)]
      rw [(show C 1 0 1 0 = C 0 1 0 1 from
        (hC.1 0 1 1 0).trans (hC.2.1 0 1 0 1))]
      rw [(show C 1 1 0 0 = C 0 0 1 1 from
        hC.2.2 0 0 1 1)]
      rw [(show C 1 2 2 1 = C 1 2 1 2 from
        hC.2.1 1 2 1 2)]
      rw [(show C 2 0 0 2 = C 0 2 0 2 from
        hC.1 0 2 0 2)]
      rw [(show C 2 0 2 0 = C 0 2 0 2 from
        (hC.1 0 2 2 0).trans (hC.2.1 0 2 0 2))]
      rw [(show C 2 1 1 2 = C 1 2 1 2 from
        hC.1 1 2 1 2)]
      rw [(show C 2 1 2 1 = C 1 2 1 2 from
        (hC.1 1 2 2 1).trans (hC.2.1 1 2 1 2))]
      rw [(show C 2 2 0 0 = C 0 0 2 2 from
        hC.2.2 0 0 2 2)]
      rw [(show C 2 2 1 1 = C 1 1 2 2 from
        hC.2.2 1 1 2 2)]
      ring
    · simp only [rs_2212, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
  · refine fin3_num_cases ?_ ?_ ?_
    · simp only [rs_2220, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 0 2 2 = C 0 2 2 2 from
        hC.1 0 2 2 2)]
      rw [(show C 2 2 0 2 = C 0 2 2 2 from
        hC.2.2 0 2 2 2)]
      rw [(show C 2 2 2 0 = C 0 2 2 2 from
        (hC.2.1 2 2 0 2).trans (hC.2.2 0 2 2 2))]
      ring
    · simp only [rs_2221, skewHooke4Pt3D, symHooke4Pt3D]
      rw [(show C 2 1 2 2 = C 1 2 2 2 from
        hC.1 1 2 2 2)]
      rw [(show C 2 2 1 2 = C 1 2 2 2 from
        hC.2.2 1 2 2 2)]
      rw [(show C 2 2 2 1 = C 1 2 2 2 from
        (hC.2.1 2 2 1 2).trans (hC.2.2 1 2 2 2))]
      ring
    · simp only [rs_2222, skewHooke4Pt3D, symHooke4Pt3D]
      ring

/-- **Exact 3D Levi-Civita–Bianchi Reconstruction Theorem (`C = S⁴(C) + Rec(K(C - S⁴(C)))`):**
In dimension `d = 3`, **every** 21-component Hooke tensor `C` (`IsHookeTensorPt3D C`) satisfies
`W(C)_{ijkl} = reconstructSkewHooke4Pt3D (christoffelTracePt3D (W(C))) i j k l` and hence
`C_{ijkl} = symHooke4Pt3D C i j k l + reconstructSkewHooke4Pt3D (K(C) - K(S⁴(C))) i j k l`
for all `81` index quadruples `(i, j, k, l) ∈ (Fin 3)⁴`! -/
theorem skewHooke4_eq_leviCivita_christoffelTrace_3D {C : Tensor4Pt3D}
    (hC : IsHookeTensorPt3D C) (i j k l : Fin 3) :
    skewHooke4Pt3D C i j k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) i j k l ∧
    C i j k l = symHooke4Pt3D C i j k l +
      reconstructSkewHooke4Pt3D
        (fun a b => christoffelTracePt3D C a b - christoffelTracePt3D (symHooke4Pt3D C) a b)
        i j k l := by
  have htr_sub : (fun a b =>
      christoffelTracePt3D C a b - christoffelTracePt3D (symHooke4Pt3D C) a b) =
      christoffelTracePt3D (skewHooke4Pt3D C) := by
    ext a b
    simp only [christoffelTracePt3D, skewHooke4Pt3D, Fin.sum_univ_three]
    ring
  rw [htr_sub]
  suffices hW : skewHooke4Pt3D C i j k l =
      reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) i j k l by
    refine ⟨hW, ?_⟩
    rw [← hW]; unfold skewHooke4Pt3D; ring
  revert i j k l
  refine fin3_num_cases ?_ ?_ ?_
  · exact fin3_num_cases (skew_lc_00 hC) (skew_lc_01 hC) (skew_lc_02 hC)
  · exact fin3_num_cases (skew_lc_10 hC) (skew_lc_11 hC) (skew_lc_12 hC)
  · exact fin3_num_cases (skew_lc_20 hC) (skew_lc_21 hC) (skew_lc_22 hC)

private lemma recSkew_frob_r0 (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hk10 : K 1 0 = K 0 1) (hk20 : K 2 0 = K 0 2) (hk21 : K 2 1 = K 1 2) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (reconstructSkewHooke4Pt3D K 0 j k l) ^ 2) =
      3 * (K 0 0) ^ 2 + 6 * (K 0 1) ^ 2 + 6 * (K 0 2) ^ 2 + 3 * (K 1 1) ^ 2 -
        6 * K 1 1 * K 2 2 + 12 * (K 1 2) ^ 2 + 3 * (K 2 2) ^ 2 := by
  simp [Fin.sum_univ_three, hk10, hk20, hk21]
  ring

private lemma recSkew_frob_r1 (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hk10 : K 1 0 = K 0 1) (hk20 : K 2 0 = K 0 2) (hk21 : K 2 1 = K 1 2) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (reconstructSkewHooke4Pt3D K 1 j k l) ^ 2) =
      3 * (K 0 0) ^ 2 - 6 * K 0 0 * K 2 2 + 6 * (K 0 1) ^ 2 + 12 * (K 0 2) ^ 2 +
        3 * (K 1 1) ^ 2 + 6 * (K 1 2) ^ 2 + 3 * (K 2 2) ^ 2 := by
  simp [Fin.sum_univ_three, hk10, hk20, hk21]
  ring

private lemma recSkew_frob_r2 (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hk10 : K 1 0 = K 0 1) (hk20 : K 2 0 = K 0 2) (hk21 : K 2 1 = K 1 2) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (reconstructSkewHooke4Pt3D K 2 j k l) ^ 2) =
      3 * (K 0 0) ^ 2 - 6 * K 0 0 * K 1 1 + 12 * (K 0 1) ^ 2 + 6 * (K 0 2) ^ 2 +
        3 * (K 1 1) ^ 2 + 6 * (K 1 2) ^ 2 + 3 * (K 2 2) ^ 2 := by
  simp [Fin.sum_univ_three, hk10, hk20, hk21]
  ring

private lemma recSkew_frob_eq {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (reconstructSkewHooke4Pt3D K i j k l) ^ 2) =
      12 * (∑ j : Fin 3, ∑ l : Fin 3, (K j l) ^ 2) -
        3 * (∑ j : Fin 3, K j j) ^ 2 := by
  have hk10 : K 1 0 = K 0 1 := by simpa using congrFun (congrFun hK.eq 0) 1
  have hk20 : K 2 0 = K 0 2 := by simpa using congrFun (congrFun hK.eq 0) 2
  have hk21 : K 2 1 = K 1 2 := by simpa using congrFun (congrFun hK.eq 1) 2
  rw [Fin.sum_univ_three, recSkew_frob_r0 K hk10 hk20 hk21,
    recSkew_frob_r1 K hk10 hk20 hk21, recSkew_frob_r2 K hk10 hk20 hk21]
  simp only [Fin.sum_univ_three, hk10, hk20, hk21]
  ring

/-- **Exact Quadratic Frobenius Identity & Sharp `3`-to-`12` Two-Sided Equivalence for `W(C)`:**
For every 3D Hooke tensor `C` (`IsHookeTensorPt3D C`), setting `KW = christoffelTracePt3D (W(C))`:
1. `∑_{i,j,k,l} W(C)_{ijkl}² = 12 ∑_{j,l} KW_{jl}² - 3 (∑_j KW_{jj})²`,
2. `3 ∑_{j,l} KW_{jl}² ≤ ∑_{i,j,k,l} W(C)_{ijkl}² ≤ 12 ∑_{j,l} KW_{jl}²`,
3. `‖C‖²_F ≤ 73 ‖S⁴(C)‖²_F + 24 ‖K(C)‖²_F`! -/
theorem skewHooke4_frobenius_sq_eq_christoffelTrace_3D {C : Tensor4Pt3D}
    (hC : IsHookeTensorPt3D C) :
    let W := skewHooke4Pt3D C
    let KW := christoffelTracePt3D W
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (W i j k l) ^ 2) =
      12 * (∑ j : Fin 3, ∑ l : Fin 3, (KW j l) ^ 2) -
        3 * (∑ j : Fin 3, KW j j) ^ 2) ∧
    (3 * (∑ j : Fin 3, ∑ l : Fin 3, (KW j l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (W i j k l) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (W i j k l) ^ 2) ≤
      12 * ∑ j : Fin 3, ∑ l : Fin 3, (KW j l) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (C i j k l) ^ 2) ≤
      73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (symHooke4Pt3D C i j k l) ^ 2) +
        24 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D C j l) ^ 2) := by
  dsimp only
  have hKW_symm : (christoffelTracePt3D (skewHooke4Pt3D C)).IsSymm := by
    rw [Matrix.IsSymm]; ext j l
    dsimp only [Matrix.transpose_apply]
    rw [christoffelTrace_skewHooke4_eq_sub_dilatation_3D hC l j,
      christoffelTrace_skewHooke4_eq_sub_dilatation_3D hC j l]
    unfold christoffelTracePt3D dilatationTracePt3D
    simp only [Fin.sum_univ_three, hC.2.2 _ j _ l, hC.2.1 _ _ l j]
  have hexact : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (skewHooke4Pt3D C i j k l) ^ 2) =
      12 * (∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2) -
        3 * (∑ j : Fin 3, christoffelTracePt3D (skewHooke4Pt3D C) j j) ^ 2 := by
    have hrec_all : ∀ i j k l : Fin 3, skewHooke4Pt3D C i j k l =
        reconstructSkewHooke4Pt3D (christoffelTracePt3D (skewHooke4Pt3D C)) i j k l :=
      fun i j k l => (skewHooke4_eq_leviCivita_christoffelTrace_3D hC i j k l).1
    simp_rw [hrec_all]
    exact recSkew_frob_eq hKW_symm
  have htr_cs : (∑ j : Fin 3, christoffelTracePt3D (skewHooke4Pt3D C) j j) ^ 2 ≤
      3 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2 := by
    let K0 := christoffelTracePt3D (skewHooke4Pt3D C)
    change (∑ j : Fin 3, K0 j j) ^ 2 ≤ 3 * ∑ j : Fin 3, ∑ l : Fin 3, (K0 j l) ^ 2
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (K0 0 0 - K0 1 1), sq_nonneg (K0 1 1 - K0 2 2),
      sq_nonneg (K0 2 2 - K0 0 0), sq_nonneg (K0 0 1), sq_nonneg (K0 0 2),
      sq_nonneg (K0 1 0), sq_nonneg (K0 1 2), sq_nonneg (K0 2 0), sq_nonneg (K0 2 1)]
  have hlow : 3 * (∑ j : Fin 3, ∑ l : Fin 3,
      (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (skewHooke4Pt3D C i j k l) ^ 2 := by
    rw [hexact]; linarith
  have hhigh : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (skewHooke4Pt3D C i j k l) ^ 2) ≤
      12 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2 := by
    rw [hexact]
    nlinarith [sq_nonneg (∑ j : Fin 3, christoffelTracePt3D (skewHooke4Pt3D C) j j)]
  have htot : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (C i j k l) ^ 2) ≤
      73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (symHooke4Pt3D C i j k l) ^ 2) +
        24 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D C j l) ^ 2 := by
    have hpyth := (hooke_sym4_skew4_frobenius_orthogonality_3D hC).2
    have hKW_split : ∑ j : Fin 3, ∑ l : Fin 3,
        (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2 ≤
        2 * (∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D C j l) ^ 2) +
          2 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (symHooke4Pt3D C) j l) ^ 2 := by
      calc (∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (skewHooke4Pt3D C) j l) ^ 2)
          ≤ ∑ j : Fin 3, ∑ l : Fin 3,
              (2 * (christoffelTracePt3D C j l) ^ 2 +
                2 * (christoffelTracePt3D (symHooke4Pt3D C) j l) ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
              have hsub : christoffelTracePt3D (skewHooke4Pt3D C) j l =
                  christoffelTracePt3D C j l - christoffelTracePt3D (symHooke4Pt3D C) j l := by
                simp only [christoffelTracePt3D, skewHooke4Pt3D, Fin.sum_univ_three]
                ring
              rw [hsub]
              nlinarith [sq_nonneg (christoffelTracePt3D C j l +
                christoffelTracePt3D (symHooke4Pt3D C) j l)]
        _ = 2 * (∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D C j l) ^ 2) +
              2 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (symHooke4Pt3D C) j l) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hKS_le : ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (symHooke4Pt3D C) j l) ^ 2 ≤
        3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (symHooke4Pt3D C i j k l) ^ 2 := by
      have h1 : ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (symHooke4Pt3D C) j l) ^ 2 ≤
          ∑ j : Fin 3, ∑ l : Fin 3, (3 * ∑ i : Fin 3, (symHooke4Pt3D C i j i l) ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          unfold christoffelTracePt3D
          simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (symHooke4Pt3D C 0 j 0 l - symHooke4Pt3D C 1 j 1 l),
            sq_nonneg (symHooke4Pt3D C 1 j 1 l - symHooke4Pt3D C 2 j 2 l),
            sq_nonneg (symHooke4Pt3D C 2 j 2 l - symHooke4Pt3D C 0 j 0 l)]
      have h2 : ∑ j : Fin 3, ∑ l : Fin 3, (3 * ∑ i : Fin 3, (symHooke4Pt3D C i j i l) ^ 2) ≤
          3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (symHooke4Pt3D C i j k l) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, (symHooke4Pt3D C i j i l) ^ 2)
            ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
                (symHooke4Pt3D C i j k l) ^ 2 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
                Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (f := fun k : Fin 3 => (symHooke4Pt3D C i j k l) ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
                (symHooke4Pt3D C i j k l) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
                (symHooke4Pt3D C i j k l) ^ 2 := Finset.sum_comm
          _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                (symHooke4Pt3D C i j k l) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact h1.trans h2
    rw [hpyth]
    linarith [hhigh, hKW_split, hKS_le]
  exact ⟨hexact, hlow, hhigh, htot⟩

/-- **Two-Sided Bijection Inverse Theorem for `reconstructSkewHooke4Pt3D`:**
For **every** symmetric `3 × 3` matrix `K` (`K.IsSymm`):
1. `reconstructSkewHooke4Pt3D K` satisfies all Hooke symmetries (`IsHookeTensorPt3D`),
2. Its total 4-symmetrization vanishes (`symHooke4Pt3D (reconstructSkewHooke4Pt3D K) = 0`),
3. Its Christoffel trace recovers `K` (`christoffelTracePt3D (reconstructSkewHooke4Pt3D K) = K`),
establishing an explicit `6`-dimensional linear isomorphism `{W : Hooke | S⁴(W) = 0} ≅ Sym²(ℝ³)`! -/
theorem reconstructSkewHooke4Pt3D_isHooke_and_trace_inverse_3D
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm) :
    IsHookeTensorPt3D (reconstructSkewHooke4Pt3D K) ∧
    (∀ i j k l : Fin 3, symHooke4Pt3D (reconstructSkewHooke4Pt3D K) i j k l = 0) ∧
    christoffelTracePt3D (reconstructSkewHooke4Pt3D K) = K := by
  have hk10 : K 1 0 = K 0 1 := by simpa using congrFun (congrFun hK.eq 0) 1
  have hk20 : K 2 0 = K 0 2 := by simpa using congrFun (congrFun hK.eq 0) 2
  have hk21 : K 2 1 = K 1 2 := by simpa using congrFun (congrFun hK.eq 1) 2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · (refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_) <;>
      simp [hk10, hk20, hk21]
  · (refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_) <;>
      simp [hk10, hk20, hk21]
  · (refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_) <;>
      simp [hk10, hk20, hk21] <;> ring
  · (refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_) <;>
      simp [symHooke4Pt3D, hk10, hk20, hk21] <;> ring
  · rw [← Matrix.ext_iff]
    (refine fin3_num_cases ?_ ?_ ?_
     all_goals refine fin3_num_cases ?_ ?_ ?_) <;>
      simp [christoffelTracePt3D, Fin.sum_univ_three, hk10, hk20, hk21] <;> ring

/-! ## Section 2: Isotropic Navier–Lamé Dual-Wave (P+S) Zero-Gauge `H⁴ × H⁴` Rigidity, Cauchy's
    1828 `λ = μ` Theorem & Full 21-Moduli Anisotropic Hooke Disjoint-Patch Recovery -/

/-- Pointwise isotropic Navier–Lamé Hooke stiffness tensor
`C_{ijkl} = dLam δ_{ij} δ_{kl} + dMu (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
def isotropicLameHookePt3D (dLam dMu : ℝ) : Tensor4Pt3D :=
  fun i j k l =>
    (if i = j ∧ k = l then dLam else 0) +
    (if i = k ∧ j = l then dMu else 0) +
    (if i = l ∧ j = k then dMu else 0)

/-- **Isotropic Navier–Lamé P-Wave / S-Wave / Christoffel-Trace Identities & Cauchy's 1828 `λ = μ`
Crystal Relation:**
1. `IsHookeTensorPt3D (isotropicLameHookePt3D dLam dMu)`,
2. Longitudinal P-wave speed-squared eigenvalue (`‖θ‖ = 1`):
   `longitudinalQuarticPt3D (isotropicLameHookePt3D dLam dMu) θ = dLam + 2 * dMu`,
3. Transverse S-wave speed-squared eigenvalue (`‖θ‖ = 1`, `‖e‖ = 1`, `⟪e, θ⟫ = 0`):
   `e^T Γ_{dLam, dMu}(θ) e = dMu`,
4. Polarization-summed Christoffel trace (`1` P-mode + `2` S-modes):
   `christoffelTracePt3D (isotropicLameHookePt3D dLam dMu) = (dLam + 4 * dMu) • I₃`,
5. **Cauchy's 1828 Relation:** `skewHooke4Pt3D (isotropicLameHookePt3D dLam dMu) ≡ 0 ↔ dLam = dMu`!
-/
theorem isotropicLameHookePt3D_properties (dLam dMu : ℝ) :
    IsHookeTensorPt3D (isotropicLameHookePt3D dLam dMu) ∧
    (∀ θ : R3, ‖θ‖ = 1 →
      longitudinalQuarticPt3D (isotropicLameHookePt3D dLam dMu) θ = dLam + 2 * dMu) ∧
    (∀ θ e : R3, ‖θ‖ = 1 → ‖e‖ = 1 → ⟪e, θ⟫ = 0 →
      dotProduct e.ofLp ((christoffelMatPt3D (isotropicLameHookePt3D dLam dMu) θ).mulVec e.ofLp) =
        dMu) ∧
    christoffelTracePt3D (isotropicLameHookePt3D dLam dMu) =
      (dLam + 4 * dMu) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    ((∀ i j k l : Fin 3, skewHooke4Pt3D (isotropicLameHookePt3D dLam dMu) i j k l = 0) ↔
      dLam = dMu) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j k l
    unfold isotropicLameHookePt3D
    have t1 : (if j = i ∧ k = l then dLam else 0) = (if i = j ∧ k = l then dLam else 0) :=
      if_congr (and_congr_left' eq_comm) rfl rfl
    have t2 : (if j = k ∧ i = l then dMu else 0) = (if i = l ∧ j = k then dMu else 0) :=
      if_congr and_comm rfl rfl
    have t3 : (if j = l ∧ i = k then dMu else 0) = (if i = k ∧ j = l then dMu else 0) :=
      if_congr and_comm rfl rfl
    rw [t1, t2, t3]; ring
  · intro i j k l
    unfold isotropicLameHookePt3D
    have t1 : (if i = j ∧ l = k then dLam else 0) = (if i = j ∧ k = l then dLam else 0) :=
      if_congr (and_congr_right' eq_comm) rfl rfl
    have t2 : (if i = l ∧ j = k then dMu else 0) = (if i = l ∧ j = k then dMu else 0) := rfl
    rw [t1]; ring
  · intro i j k l
    unfold isotropicLameHookePt3D
    have t1 : (if k = l ∧ i = j then dLam else 0) = (if i = j ∧ k = l then dLam else 0) :=
      if_congr and_comm rfl rfl
    have t2 : (if k = i ∧ l = j then dMu else 0) = (if i = k ∧ j = l then dMu else 0) :=
      if_congr (and_congr eq_comm eq_comm) rfl rfl
    have t3 : (if k = j ∧ l = i then dMu else 0) = (if i = l ∧ j = k then dMu else 0) :=
      if_congr ((and_congr eq_comm eq_comm).trans and_comm) rfl rfl
    rw [t1, t2, t3]
  · intro θ hθ
    have hnsq : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by
      have h1 := norm_sq_R3_eq_sum θ
      rw [hθ, one_pow, Fin.sum_univ_three] at h1
      linarith
    simp only [longitudinalQuarticPt3D, isotropicLameHookePt3D, Fin.sum_univ_three, Fin.isValue,
      and_self, ↓reduceIte]
    norm_num
    calc _ = (dLam + 2 * dMu) * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) ^ 2 := by ring
      _ = dLam + 2 * dMu := by rw [hnsq]; ring
  · intro θ e hθ he heθ
    have hθsq : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by
      have h1 := norm_sq_R3_eq_sum θ
      rw [hθ, one_pow, Fin.sum_univ_three] at h1; linarith
    have hesq : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
      have h1 := norm_sq_R3_eq_sum e
      rw [he, one_pow, Fin.sum_univ_three] at h1; linarith
    have hdot0 : e 0 * θ 0 + e 1 * θ 1 + e 2 * θ 2 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three] at heθ
      linarith
    simp only [christoffelMatPt3D, isotropicLameHookePt3D, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, Fin.isValue, and_self, ↓reduceIte]
    norm_num
    calc _ = (dLam + dMu) * (e 0 * θ 0 + e 1 * θ 1 + e 2 * θ 2) ^ 2 +
          dMu * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) := by ring
      _ = dMu := by rw [hdot0, hesq, hθsq]; ring
  · ext j l
    fin_cases j <;> fin_cases l <;>
      simp [christoffelTracePt3D, isotropicLameHookePt3D, Fin.sum_univ_three] <;> ring
  · constructor
    · intro hall
      have h0011 := hall 0 0 1 1
      simp only [skewHooke4Pt3D, symHooke4Pt3D, isotropicLameHookePt3D, Fin.isValue] at h0011
      norm_num at h0011
      linarith
    · rintro rfl i j k l
      unfold skewHooke4Pt3D symHooke4Pt3D isotropicLameHookePt3D
      have a1 : (if i = k ∧ l = j then dLam else 0) = (if i = k ∧ j = l then dLam else 0) :=
        if_congr (and_congr_right' eq_comm) rfl rfl
      have a2 : (if i = l ∧ k = j then dLam else 0) = (if i = l ∧ j = k then dLam else 0) :=
        if_congr (and_congr_right' eq_comm) rfl rfl
      have a3 : (if i = j ∧ k = l then dLam else 0) = (if i = j ∧ k = l then dLam else 0) := rfl
      have b1 : (if i = j ∧ l = k then dLam else 0) = (if i = j ∧ k = l then dLam else 0) :=
        if_congr (and_congr_right' eq_comm) rfl rfl
      rw [a1, a2, b1]; ring

/-- **Automatic `(1 / 3)`-Harmonic Coordinate Gauge of Every Conformal Metric `c(z) I₃`:**
Every `C¹` conformal perturbation `conformalAniso3D c` on `ℝ³` satisfies
`IsKappaHarmonicGauge3D (1 / 3) (conformalAniso3D c)` **unconditionally**
(`div(c I₃) = ∇c = (1 / 3) ∇(tr(c I₃))`, `κ = 1 / 3 ≠ 1`, `K_{1/3} = 7 / 2`)! -/
theorem isKappaHarmonicGauge3D_one_third_conformalAniso3D {c : R3 → ℝ}
    (hc_cd : ContDiff ℝ (1 : ℕ∞) c) :
    IsKappaHarmonicGauge3D (1 / 3 : ℝ) (conformalAniso3D c) := by
  intro z j
  have htr_eq : traceAniso3D (conformalAniso3D c) = fun y => (3 : ℝ) * c y := by
    funext y
    simp only [traceAniso3D, conformalAniso3D, Fin.sum_univ_three, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  have hd_tr : dR3 j (traceAniso3D (conformalAniso3D c)) z = 3 * dR3 j c z := by
    rw [htr_eq, dR3_const_mul_apply (3 : ℝ) (hc_cd.differentiable one_ne_zero) j z]
  have hdiv_eq : divAniso3D (conformalAniso3D c) z j = dR3 j c z := by
    unfold divAniso3D
    rw [Finset.sum_eq_single j]
    · have ej : (fun y : R3 => conformalAniso3D c y j j) = c := by
        funext y; simp [conformalAniso3D]
      rw [ej]
    · intro k _ hkj
      have ek : (fun y : R3 => conformalAniso3D c y j k) = fun _ => 0 := by
        funext y
        rw [conformalAniso3D, Matrix.smul_apply, Matrix.one_apply_ne hkj.symm, smul_zero]
      rw [ek]; unfold dR3; simp
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hdiv_eq, hd_tr]
  ring

/-- **Zero-Gauge Isotropic Navier–Lamé Dual-Wave (Joint P-Wave + S-Wave) Finite-Sensor-Array
Disjoint-Patch Squared-Logarithmic Stability (`dLam` and `dMu` Recovered Simultaneously):**
Given two `C⁵` compactly supported isotropic Lamé perturbation pairs `(dLam₁, dMu₁)` and
`(dLam₂, dMu₂)` (`supp ⊂ closedBall 0 R_0`, `3 * R_0 ≤ R_Ω`), where P-wave slowness perturbation is
`cP_m(z) = dLam_m(z) + 2 dMu_m(z)` and S-wave slowness perturbation is `cS_m(z) = dMu_m(z)`, noisy
travel times measured at a finite transceiver array `P_minus × Q_plus ⊂ Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`)
simultaneously bound **both `‖dMu₁ - dMu₂‖²_{L²(ℝ³)}` AND `‖dLam₁ - dLam₂‖²_{L²(ℝ³)}` with zero
gauge hypotheses** at the sharp squared-log rate `O(1 / (log(1 / η_disc))²)`! -/
theorem isotropic_lame_dual_wave_discrete_array_disjoint_patch_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε L_grad M_SV0 M_SV1 h_minus h_plus δ_clock : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ_clock) (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad + 1) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {dLam₁ dLam₂ dMu₁ dMu₂ : R3 → ℝ}
    (hLam₁_cd : ContDiff ℝ (5 : ℕ∞) dLam₁) (hLam₂_cd : ContDiff ℝ (5 : ℕ∞) dLam₂)
    (hMu₁_cd : ContDiff ℝ (5 : ℕ∞) dMu₁) (hMu₂_cd : ContDiff ℝ (5 : ℕ∞) dMu₂)
    (hsupp_Lam₁ : ∀ z : R3, R_0 < ‖z‖ → dLam₁ z = 0)
    (hsupp_Lam₂ : ∀ z : R3, R_0 < ‖z‖ → dLam₂ z = 0)
    (hsupp_Mu₁ : ∀ z : R3, R_0 < ‖z‖ → dMu₁ z = 0)
    (hsupp_Mu₂ : ∀ z : R3, R_0 < ‖z‖ → dMu₂ z = 0)
    (hP₁_bd : ∀ z : R3, |dLam₁ z + 2 * dMu₁ z| ≤ ε)
    (hP₂_bd : ∀ z : R3, |dLam₂ z + 2 * dMu₂ z| ≤ ε)
    (hS₁_bd : ∀ z : R3, |dMu₁ z| ≤ ε) (hS₂_bd : ∀ z : R3, |dMu₂ z| ≤ ε)
    (hP₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D (fun y => dLam₁ y + 2 * dMu₁ y))) z w| ≤
        (L_grad * ε) * ‖w‖)
    (hP₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D (fun y => dLam₂ y + 2 * dMu₂ y))) z w| ≤
        (L_grad * ε) * ‖w‖)
    (hS₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D dMu₁)) z w| ≤ (L_grad * ε) * ‖w‖)
    (hS₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (conformalAniso3D dMu₂)) z w| ≤ (L_grad * ε) * ‖w‖)
    (hPSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D (fun y => dLam₁ y + 2 * dMu₁ y)) z i j| ≤ M_SV0)
    (hPSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D (fun y => dLam₂ y + 2 * dMu₂ y)) z i j| ≤ M_SV0)
    (hPSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D
        (conformalAniso3D (fun u => dLam₁ u + 2 * dMu₁ u)) y i j) z| ≤ M_SV1)
    (hPSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D
        (conformalAniso3D (fun u => dLam₂ u + 2 * dMu₂ u)) y i j) z| ≤ M_SV1)
    (hSSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D dMu₁) z i j| ≤ M_SV0)
    (hSSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (conformalAniso3D dMu₂) z i j| ≤ M_SV0)
    (hSSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D dMu₁) y i j) z| ≤ M_SV1)
    (hSSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (conformalAniso3D dMu₂) y i j) z| ≤ M_SV1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_P : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            conformalAniso3D (fun y => dLam₁ y + 2 * dMu₁ y) z) 0 (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            conformalAniso3D (fun y => dLam₂ y + 2 * dMu₂ y) z) 0 (P_minus i) (Q_plus j)| ≤
        δ_clock)
    (hrev_P : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            conformalAniso3D (fun y => dLam₁ y + 2 * dMu₁ y) z) 0 (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            conformalAniso3D (fun y => dLam₂ y + 2 * dMu₂ y) z) 0 (Q_plus j) (P_minus i)| ≤
        δ_clock)
    (hfwd_S : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D dMu₁ z) 0
          (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D dMu₂ z) 0
          (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_S : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D dMu₁ z) 0
          (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D dMu₂ z) 0
          (Q_plus j) (P_minus i)| ≤ δ_clock)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_grad + 1) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_grad + 1) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let δ_disc := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let C_cal := 5 + 9 * (R_Ω * L_grad + 1) ^ 2
    let η_disc := (2048 * R_0 ^ 2 / α ^ 2) * (2 * δ_disc + 24 * R_Ω * C_cal * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∫ z : R3, (dMu₁ z - dMu₂ z) ^ 2) ≤
      ((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 ∧
    (∫ z : R3, (dLam₁ z - dLam₂ z) ^ 2) ≤
      ((153090 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 := by
  intro α N θ_α L δ_disc C_cal η_disc A_SV C_SV
  let cP₁ : R3 → ℝ := fun z => dLam₁ z + 2 * dMu₁ z
  let cP₂ : R3 → ℝ := fun z => dLam₂ z + 2 * dMu₂ z
  have hcP₁_cd : ContDiff ℝ (5 : ℕ∞) cP₁ := hLam₁_cd.add (contDiff_const.mul hMu₁_cd)
  have hcP₂_cd : ContDiff ℝ (5 : ℕ∞) cP₂ := hLam₂_cd.add (contDiff_const.mul hMu₂_cd)
  have hcP₁_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D cP₁ z = 0 := fun z hz => by
    unfold conformalAniso3D; dsimp only [cP₁]
    rw [hsupp_Lam₁ z hz, hsupp_Mu₁ z hz]; norm_num
  have hcP₂_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D cP₂ z = 0 := fun z hz => by
    unfold conformalAniso3D; dsimp only [cP₂]
    rw [hsupp_Lam₂ z hz, hsupp_Mu₂ z hz]; norm_num
  have hcS₁_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D dMu₁ z = 0 := fun z hz => by
    unfold conformalAniso3D; rw [hsupp_Mu₁ z hz, zero_smul]
  have hcS₂_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D dMu₂ z = 0 := fun z hz => by
    unfold conformalAniso3D; rw [hsupp_Mu₂ z hz, zero_smul]
  have hconf_op : ∀ {c : R3 → ℝ}, (∀ z : R3, |c z| ≤ ε) →
      ∀ (z u₁ u₂ : R3),
        |dotProduct u₁.ofLp ((conformalAniso3D c z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖ :=
    fun {c} hbd z u₁ u₂ => by
      unfold conformalAniso3D
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
      have hcs : |dotProduct u₁.ofLp u₂.ofLp| ≤ ‖u₁‖ * ‖u₂‖ := by
        have h1 : dotProduct u₁.ofLp u₂.ofLp = ⟪u₁, u₂⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          exact dotProduct_comm _ _
        rw [h1]; exact abs_real_inner_le_norm u₁ u₂
      calc |c z| * |dotProduct u₁.ofLp u₂.ofLp|
          ≤ ε * (‖u₁‖ * ‖u₂‖) := mul_le_mul (hbd z) hcs (abs_nonneg _) hε_nn
        _ = ε * ‖u₁‖ * ‖u₂‖ := by ring
  have hconf_symm : ∀ (f : R3 → ℝ) (z : R3), (conformalAniso3D f z).IsSymm := fun f z => by
    rw [Matrix.IsSymm]; ext a b; simp [conformalAniso3D, Matrix.one_apply, eq_comm]
  have hzero_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun _ : R3 => (0 : R3) k) :=
    fun _ => contDiff_const
  have hzero_supp' : ∀ z : R3, R_0 < ‖z‖ → (fun _ : R3 => (0 : R3)) z = 0 := fun _ _ => rfl
  have hzero_bd : ∀ _ : R3, ‖(0 : R3)‖ ≤ ε := fun _ => by rw [norm_zero]; exact hε_nn
  have hzero_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun _ : R3 => ⟪θ, (0 : R3)⟫) z w| ≤ ((0 : ℝ) * ε) * ‖w‖ := fun _ _ _ _ => by
    simp
  have hzero_F0 : ∀ (z : R3) (i j : Fin 3), |curl3D (fun _ => (0 : R3)) z i j| ≤ (0 : ℝ) :=
    fun z i j => by unfold curl3D dR3; simp
  have hzero_F1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D (fun _ => (0 : R3)) y i j) z| ≤ (0 : ℝ) :=
    fun z i j k => by
      have hc0 : (fun y : R3 => curl3D (fun _ => (0 : R3)) y i j) = fun _ => 0 := by
        funext y; unfold curl3D dR3; simp
      rw [hc0]; unfold dR3; simp
  have hzero_div : ∀ z : R3, divVec3D (fun _ => (0 : R3)) z = 0 := fun z => by
    unfold divVec3D dR3; simp
  have hMw0 : (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) * ε ≤ 1 / 2 := by simpa using hMw_le
  have hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) := by
    simpa using hη_pos
  have hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) < 1 := by
    simpa using hη_lt1
  have hκ_ne : (1 / 3 : ℝ) ≠ 1 := by norm_num
  have hS_res := discrete_sensor_array_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hhm_nn hhp_nn hε_nn hε_le
    hLg_nn le_rfl hMw0 hMSV0_nn hMSV1_nn le_rfl le_rfl hκ_ne hθ₀
    (contDiff_conformalAniso3D hMu₁_cd) (contDiff_conformalAniso3D hMu₂_cd)
    (hconf_symm dMu₁) (hconf_symm dMu₂)
    hcS₁_supp hcS₂_supp hzero_cd hzero_cd hzero_supp' hzero_supp'
    ⟨isKappaHarmonicGauge3D_one_third_conformalAniso3D (hMu₁_cd.of_le (by norm_num)), hzero_div⟩
    ⟨isKappaHarmonicGauge3D_one_third_conformalAniso3D (hMu₂_cd.of_le (by norm_num)), hzero_div⟩
    (hconf_op hS₁_bd) (hconf_op hS₂_bd) hS₁_lip hS₂_lip
    hSSV₁_bd hSSV₂_bd hSSV₁_d hSSV₂_d
    hzero_bd hzero_bd hzero_lip hzero_lip hzero_F0 hzero_F0 hzero_F1 hzero_F1
    hP_in hQ_in hP_mesh hQ_mesh hfwd_S hrev_S hη0_pos hη0_lt1
  have hP_res := discrete_sensor_array_full_randers_9param_H4_H1_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hhm_nn hhp_nn hε_nn hε_le
    hLg_nn le_rfl hMw0 hMSV0_nn hMSV1_nn le_rfl le_rfl hκ_ne hθ₀
    (contDiff_conformalAniso3D hcP₁_cd) (contDiff_conformalAniso3D hcP₂_cd)
    (hconf_symm cP₁) (hconf_symm cP₂)
    hcP₁_supp hcP₂_supp hzero_cd hzero_cd hzero_supp' hzero_supp'
    ⟨isKappaHarmonicGauge3D_one_third_conformalAniso3D (hcP₁_cd.of_le (by norm_num)), hzero_div⟩
    ⟨isKappaHarmonicGauge3D_one_third_conformalAniso3D (hcP₂_cd.of_le (by norm_num)), hzero_div⟩
    (hconf_op hP₁_bd) (hconf_op hP₂_bd) hP₁_lip hP₂_lip
    hPSV₁_bd hPSV₂_bd hPSV₁_d hPSV₂_d
    hzero_bd hzero_bd hzero_lip hzero_lip hzero_F0 hzero_F0 hzero_F1 hzero_F1
    hP_in hQ_in hP_mesh hQ_mesh hfwd_P hrev_P hη0_pos hη0_lt1
  have hconf_frob : ∀ (f₁ f₂ : R3 → ℝ),
      3 * (∫ z : R3, (f₁ z - f₂ z) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (conformalAniso3D f₁ z i j - conformalAniso3D f₂ z i j) ^ 2 :=
    fun f₁ f₂ => by
      have hdiag : ∀ i : Fin 3,
          ∫ z : R3, (f₁ z - f₂ z) ^ 2 =
            ∫ z : R3, (conformalAniso3D f₁ z i i - conformalAniso3D f₂ z i i) ^ 2 := fun i =>
        integral_congr_ae (Eventually.of_forall fun z => by simp [conformalAniso3D])
      have hrow : ∀ i : Fin 3,
          ∫ z : R3, (f₁ z - f₂ z) ^ 2 ≤
            ∑ j : Fin 3, ∫ z : R3, (conformalAniso3D f₁ z i j - conformalAniso3D f₂ z i j) ^ 2 :=
        fun i => by
          rw [hdiag i]
          exact Finset.single_le_sum
            (f := fun j : Fin 3 =>
              ∫ z : R3, (conformalAniso3D f₁ z i j - conformalAniso3D f₂ z i j) ^ 2)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
      calc 3 * (∫ z : R3, (f₁ z - f₂ z) ^ 2)
          = ∑ _i : Fin 3, ∫ z : R3, (f₁ z - f₂ z) ^ 2 := by simp
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              ∫ z : R3, (conformalAniso3D f₁ z i j - conformalAniso3D f₂ z i j) ^ 2 :=
            Finset.sum_le_sum fun i _ => hrow i
  have hη_eq : (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ_disc + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) =
      η_disc := by dsimp only [η_disc, C_cal]; ring
  have hS_bound : (∫ z : R3, (dMu₁ z - dMu₂ z) ^ 2) ≤
      ((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 := by
    have h3 := (hconf_frob dMu₁ dMu₂).trans hS_res.2.1
    have h3' : 3 * (∫ z : R3, (dMu₁ z - dMu₂ z) ^ 2) ≤
        3 * (((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) := by
      refine h3.trans_eq ?_
      change 6561 * R_0 ^ 8 * (2 + 6 * (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ)) ^ 2) *
        (C_SV / (Real.log (1 / ((2048 * R_0 ^ 2 / α ^ 2) *
          (2 * δ_disc + 24 * R_Ω *
            (5 + 9 * (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2)))) ^ 2) = _
      rw [hη_eq]; ring
    linarith
  have hP_bound : (∫ z : R3, (cP₁ z - cP₂ z) ^ 2) ≤
      ((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 := by
    have h3 := (hconf_frob cP₁ cP₂).trans hP_res.2.1
    have h3' : 3 * (∫ z : R3, (cP₁ z - cP₂ z) ^ 2) ≤
        3 * (((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) := by
      refine h3.trans_eq ?_
      change 6561 * R_0 ^ 8 * (2 + 6 * (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ)) ^ 2) *
        (C_SV / (Real.log (1 / ((2048 * R_0 ^ 2 / α ^ 2) *
          (2 * δ_disc + 24 * R_Ω *
            (5 + 9 * (R_Ω * (L_grad + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2)))) ^ 2) = _
      rw [hη_eq]; ring
    linarith
  have hLam_bound : (∫ z : R3, (dLam₁ z - dLam₂ z) ^ 2) ≤
      ((153090 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 := by
    have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
        Integrable f volume := fun {f} hfc hfs =>
      hfc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (hfs z (not_le.mp hgt)))
    have hi_Lam : Integrable (fun z : R3 => (dLam₁ z - dLam₂ z) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (dLam₁ z - dLam₂ z) ^ 2)
        ((hLam₁_cd.continuous.sub hLam₂_cd.continuous).pow 2) fun z hz => by
          rw [hsupp_Lam₁ z hz, hsupp_Lam₂ z hz, sub_self, zero_pow two_ne_zero]
    have hi_P : Integrable (fun z : R3 => 2 * (cP₁ z - cP₂ z) ^ 2) volume :=
      (hcs_mk (f := fun z : R3 => (cP₁ z - cP₂ z) ^ 2)
        ((hcP₁_cd.continuous.sub hcP₂_cd.continuous).pow 2) fun z hz => by
          dsimp only [cP₁, cP₂]
          rw [hsupp_Lam₁ z hz, hsupp_Lam₂ z hz, hsupp_Mu₁ z hz, hsupp_Mu₂ z hz];
          norm_num).const_mul 2
    have hi_S : Integrable (fun z : R3 => 8 * (dMu₁ z - dMu₂ z) ^ 2) volume :=
      (hcs_mk (f := fun z : R3 => (dMu₁ z - dMu₂ z) ^ 2)
        ((hMu₁_cd.continuous.sub hMu₂_cd.continuous).pow 2) fun z hz => by
          rw [hsupp_Mu₁ z hz, hsupp_Mu₂ z hz, sub_self, zero_pow two_ne_zero]).const_mul 8
    have hi_PS : Integrable
        (fun z : R3 => 2 * (cP₁ z - cP₂ z) ^ 2 + 8 * (dMu₁ z - dMu₂ z) ^ 2) volume :=
      hi_P.add hi_S
    have hmono : (∫ z : R3, (dLam₁ z - dLam₂ z) ^ 2) ≤
        ∫ z : R3, (2 * (cP₁ z - cP₂ z) ^ 2 + 8 * (dMu₁ z - dMu₂ z) ^ 2) :=
      integral_mono_ae hi_Lam hi_PS (Eventually.of_forall fun z => by
        dsimp only [cP₁, cP₂]
        nlinarith [sq_nonneg ((cP₁ z - cP₂ z) + 2 * (dMu₁ z - dMu₂ z))])
    rw [integral_add hi_P hi_S, integral_const_mul, integral_const_mul] at hmono
    calc (∫ z : R3, (dLam₁ z - dLam₂ z) ^ 2)
        ≤ 2 * (∫ z : R3, (cP₁ z - cP₂ z) ^ 2) + 8 * ∫ z : R3, (dMu₁ z - dMu₂ z) ^ 2 := hmono
      _ ≤ 2 * (((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) +
            8 * (((15309 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2) := by
          linarith [hP_bound, hS_bound]
      _ = ((153090 / 2 : ℝ) * R_0 ^ 8 * C_SV) / (Real.log (1 / η_disc)) ^ 2 := by ring
  exact ⟨hS_res.1, hS_bound, hLam_bound⟩

/-- **Sharp Single-Mode P-Wave-Only & S-Wave-Only Exact Invisibility Obstructions:**
Proves that **neither P-wave travel times alone nor S-wave travel times alone** can recover
`(dLam, dMu)`, even from **full-boundary (`∂Ω × ∂Ω`) exact (`δ = 0`) travel times**:
1. **P-wave-only blind spot:** `dLam_P = -2 c_bump ≠ 0`, `dMu_P = c_bump ≠ 0` gives
   `dLam_P + 2 dMu_P ≡ 0` and exact Euclidean P-wave distance `riemDist Ω g_P p q = ‖q - p‖` for
   **all** `p, q ∈ Ω`!
2. **S-wave-only blind spot:** `dLam_S = c_bump ≠ 0`, `dMu_S ≡ 0` gives exact Euclidean S-wave
   distance `riemDist Ω g_S p q = ‖q - p‖` for **all** `p, q ∈ Ω`! -/
theorem isotropic_lame_single_mode_P_only_and_S_only_invisibility_obstruction_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (dLam_P dMu_P dLam_S dMu_S : R3 → ℝ),
      (∀ m : ℕ,
        ContDiff ℝ ((m : ℕ) : ℕ∞) dLam_P ∧ ContDiff ℝ ((m : ℕ) : ℕ∞) dMu_P ∧
        ContDiff ℝ ((m : ℕ) : ℕ∞) dLam_S ∧ ContDiff ℝ ((m : ℕ) : ℕ∞) dMu_S) ∧
      (∀ z : R3, R_0 < ‖z‖ → dLam_P z = 0 ∧ dMu_P z = 0 ∧ dLam_S z = 0 ∧ dMu_S z = 0) ∧
      (∃ z : R3, dLam_P z ≠ 0 ∧ dMu_P z ≠ 0 ∧ dLam_S z ≠ 0) ∧
      (∀ p ∈ Metric.closedBall (0 : R3) R_Ω, ∀ q ∈ Metric.closedBall (0 : R3) R_Ω,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          conformalAniso3D (fun y => dLam_P y + 2 * dMu_P y) z) p q = ‖q - p‖ ∧
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          conformalAniso3D dMu_S z) p q = ‖q - p‖) := by
  obtain ⟨c_bump, z_star, hc_cd, hc_supp, _, hc_zs, _, _⟩ :=
    finite_sensor_array_exact_invisibility_obstruction_3D
      hR0_pos hR0_core hε_pos hε_le (∅ : Finset (R3 × R3)) (by simp)
  let dMu_P : R3 → ℝ := c_bump
  let dLam_P : R3 → ℝ := fun z => -2 * c_bump z
  let dLam_S : R3 → ℝ := c_bump
  let dMu_S : R3 → ℝ := fun _ => 0
  refine ⟨dLam_P, dMu_P, dLam_S, dMu_S,
    fun m => ⟨contDiff_const.mul (hc_cd m), hc_cd m, hc_cd m, contDiff_const⟩,
    fun z hz => ⟨by dsimp only [dLam_P]; rw [hc_supp z hz, mul_zero],
      hc_supp z hz, hc_supp z hz, rfl⟩,
    ⟨z_star,
      by dsimp only [dLam_P]; rw [hc_zs]; linarith,
      by dsimp only [dMu_P]; rw [hc_zs]; linarith,
      by dsimp only [dLam_S]; rw [hc_zs]; linarith⟩,
    ?_⟩
  intro p hp q hq
  classical
  obtain ⟨_, _, _, _, _, _, _, hexact_pq⟩ :=
    finite_sensor_array_exact_invisibility_obstruction_3D
      hR0_pos hR0_core hε_pos hε_le ({(p, q)} : Finset (R3 × R3))
      (fun e he => by rw [Finset.mem_singleton] at he; subst he; exact ⟨hp, hq⟩)
  have hflat := (hexact_pq (p, q) (Finset.mem_singleton_self (p, q))).2.1
  have hP_flat : (fun z : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      conformalAniso3D (fun y => dLam_P y + 2 * dMu_P y) z) =
      fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext z; unfold conformalAniso3D; dsimp only [dLam_P, dMu_P]
    have h0 : -2 * c_bump z + 2 * c_bump z = 0 := by ring
    rw [h0, zero_smul, add_zero]
  have hS_flat : (fun z : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D dMu_S z) =
      fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext z; unfold conformalAniso3D; dsimp only [dMu_S]; rw [zero_smul, add_zero]
  rw [hP_flat, hS_flat]
  exact ⟨hflat, hflat⟩

private lemma integral_sum1_R3D {G : Fin 3 → R3 → ℝ}
    (hG : ∀ a : Fin 3, Integrable (G a) volume) :
    (∑ a : Fin 3, ∫ z : R3, G a z) = (∫ z : R3, ∑ a : Fin 3, G a z) ∧
    Integrable (fun z : R3 => ∑ a : Fin 3, G a z) volume := by
  simp only [Fin.sum_univ_three]
  have h01 : Integrable (fun z : R3 => G 0 z + G 1 z) volume := (hG 0).add (hG 1)
  have h012 : Integrable (fun z : R3 => (G 0 z + G 1 z) + G 2 z) volume := h01.add (hG 2)
  exact ⟨by rw [← integral_add (hG 0) (hG 1), ← integral_add h01 (hG 2)], h012⟩

private lemma integral_sum2_R3D {G : Fin 3 → Fin 3 → R3 → ℝ}
    (hG : ∀ a b : Fin 3, Integrable (G a b) volume) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, G a b z) =
      (∫ z : R3, ∑ a : Fin 3, ∑ b : Fin 3, G a b z) ∧
    Integrable (fun z : R3 => ∑ a : Fin 3, ∑ b : Fin 3, G a b z) volume := by
  have h1 := fun a : Fin 3 => integral_sum1_R3D (hG a)
  have h2 := integral_sum1_R3D (fun a => (h1 a).2)
  refine ⟨?_, h2.2⟩
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∫ z : R3, G a b z)
      = ∑ a : Fin 3, ∫ z : R3, ∑ b : Fin 3, G a b z :=
        Finset.sum_congr rfl fun a _ => (h1 a).1
    _ = ∫ z : R3, ∑ a : Fin 3, ∑ b : Fin 3, G a b z := h2.1

private lemma integral_sum4_R3D {F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R3 → ℝ}
    (hF : ∀ i j k l : Fin 3, Integrable (F i j k l) volume) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∫ z : R3, F i j k l z) =
      (∫ z : R3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l z) ∧
    Integrable
      (fun z : R3 => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l z)
      volume := by
  have h1 := fun i j : Fin 3 => integral_sum2_R3D (hF i j)
  have h2 := integral_sum2_R3D (fun i j => (h1 i j).2)
  refine ⟨?_, h2.2⟩
  calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∫ z : R3, F i j k l z)
      = ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l z :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h1 i j).1
    _ = ∫ z : R3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l z := h2.1

/-- **Global `L²(ℝ³)` 21-Moduli Hooke Decomposition Bound (`73 ‖S⁴(C)‖²_{L²} + 24 ‖K(C)‖²_{L²}`):**
For any two continuous Hooke tensor fields `C₁, C₂ : HookeField3D` supported in `closedBall 0 R_0`:
$$\sum_{i,j,k,l} \int_{\mathbb{R}^3} (C_1 - C_2)_{ijkl}^2 \le
  73 \sum_{i,j,k,l} \int_{\mathbb{R}^3} S^4(C_1 - C_2)_{ijkl}^2 +
  24 \sum_{j,l} \int_{\mathbb{R}^3} K(C_1 - C_2)_{jl}^2!$$ -/
theorem hookeField_L2_le_symHooke4_and_christoffelTrace_L2_3D {R_0 : ℝ}
    {C₁ C₂ : HookeField3D}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2) +
      24 * (∑ j : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l) ^ 2) := by
  let D : HookeField3D := fun z i j k l => C₁ z i j k l - C₂ z i j k l
  have hD_hooke : ∀ z : R3, IsHookeTensorPt3D (D z) := fun z =>
    ⟨fun i j k l => by dsimp only [D]; rw [(hH₁ z).1 i j k l, (hH₂ z).1 i j k l],
     fun i j k l => by dsimp only [D]; rw [(hH₁ z).2.1 i j k l, (hH₂ z).2.1 i j k l],
     fun i j k l => by dsimp only [D]; rw [(hH₁ z).2.2 i j k l, (hH₂ z).2.2 i j k l]⟩
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hD_int : ∀ i j k l : Fin 3, Integrable (fun z : R3 => (D z i j k l) ^ 2) volume :=
    fun i j k l =>
      hcs_mk (f := fun z : R3 => (D z i j k l) ^ 2)
        (((hC₁_cont i j k l).sub (hC₂_cont i j k l)).pow 2) fun z hz => by
          dsimp only [D]; rw [hsupp₁ z hz i j k l, hsupp₂ z hz i j k l, sub_self,
            zero_pow two_ne_zero]
  have hS_eq : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (D z) i j k l =
        symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l := fun z i j k l => by
    unfold symHooke4Pt3D; dsimp only [D]; ring
  have hK_eq : ∀ (z : R3) (j l : Fin 3),
      christoffelTracePt3D (D z) j l =
        christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l := fun z j l => by
    unfold christoffelTracePt3D; dsimp only [D]; simp only [Fin.sum_univ_three]; ring
  have hS_int : ∀ i j k l : Fin 3,
      Integrable (fun z : R3 => (symHooke4Pt3D (D z) i j k l) ^ 2) volume := fun i j k l => by
    have hc : Continuous (fun z : R3 => symHooke4Pt3D (D z) i j k l) := by
      unfold symHooke4Pt3D
      exact (((((hC₁_cont i j k l).sub (hC₂_cont i j k l)).add
        ((hC₁_cont i k l j).sub (hC₂_cont i k l j))).add
        ((hC₁_cont i l j k).sub (hC₂_cont i l j k)))).div_const 3
    exact hcs_mk (f := fun z : R3 => (symHooke4Pt3D (D z) i j k l) ^ 2) (hc.pow 2) fun z hz => by
      unfold symHooke4Pt3D; dsimp only [D]
      rw [hsupp₁ z hz i j k l, hsupp₂ z hz i j k l,
        hsupp₁ z hz i k l j, hsupp₂ z hz i k l j,
        hsupp₁ z hz i l j k, hsupp₂ z hz i l j k]
      norm_num
  have hK_int : ∀ j l : Fin 3,
      Integrable (fun z : R3 => (christoffelTracePt3D (D z) j l) ^ 2) volume := fun j l => by
    have hc : Continuous (fun z : R3 => christoffelTracePt3D (D z) j l) := by
      have heq : (fun z : R3 => christoffelTracePt3D (D z) j l) =
          fun z => D z 0 j 0 l + D z 1 j 1 l + D z 2 j 2 l := by
        funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact ((((hC₁_cont 0 j 0 l).sub (hC₂_cont 0 j 0 l)).add
        ((hC₁_cont 1 j 1 l).sub (hC₂_cont 1 j 1 l))).add
        ((hC₁_cont 2 j 2 l).sub (hC₂_cont 2 j 2 l)))
    exact hcs_mk (f := fun z : R3 => (christoffelTracePt3D (D z) j l) ^ 2) (hc.pow 2) fun z hz => by
      unfold christoffelTracePt3D; dsimp only [D]
      simp only [Fin.sum_univ_three, hsupp₁ z hz, hsupp₂ z hz]
      norm_num
  obtain ⟨hsum_D, hi_Dtot⟩ := integral_sum4_R3D hD_int
  obtain ⟨hsum_S, hi_Sraw⟩ := integral_sum4_R3D hS_int
  obtain ⟨hsum_K, hi_Kraw⟩ := integral_sum2_R3D hK_int
  simp_rw [← hS_eq, ← hK_eq]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (D z i j k l) ^ 2) ≤ _
  rw [hsum_D, hsum_S, hsum_K, ← integral_const_mul, ← integral_const_mul]
  have hi_Stot := hi_Sraw.const_mul 73
  have hi_Ktot := hi_Kraw.const_mul 24
  rw [← integral_add hi_Stot hi_Ktot]
  exact integral_mono_ae hi_Dtot (hi_Stot.add hi_Ktot) (Eventually.of_forall fun z =>
    (skewHooke4_frobenius_sq_eq_christoffelTrace_3D (hD_hooke z)).2.2.2)

/-- **Headline Full 21-Moduli 3D Triclinic Hooke Elasticity Disjoint-Patch & Exact Uniqueness
Theorem (`κ ≠ 1`):**
Suppose `C₁, C₂ : HookeField3D` are two `C⁵` compactly supported 21-component Hooke elasticity
perturbations on `closedBall 0 R_Ω` (`supp ⊂ closedBall 0 R_0`, `0 < R_0`) whose polarization-summed
Christoffel trace tensors `K_m(z) = christoffelTracePt3D (C_m z)` satisfy `IsKappaHarmonicGauge3D κ`
(`κ ≠ 1`). If their longitudinal qP 4-symmetrizations match (`S⁴(C₁) = S⁴(C₂)`) and their
Christoffel trace 2-tensor X-ray transforms `rayTransform2 (realAnisoToSymTensor2 K_m)` match on any
open direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then **all 81 (`21` independent) Hooke
stiffness moduli agree identically everywhere on `ℝ³`**: `∀ z i j k l, C₁ z i j k l = C₂ z i j k l`!
-/
theorem full_21moduli_hooke_disjoint_patch_exact_uniqueness_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hgauge₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hS4_eq : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₁ z) i j k l = symHooke4Pt3D (C₂ z) i j k l)
    (hcap_K_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₁ z))) x θ =
        rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₂ z))) x θ) :
    ∀ (z : R3) (i j k l : Fin 3), C₁ z i j k l = C₂ z i j k l := by
  let K₁ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₁ z)
  let K₂ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₂ z)
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₁ z j l) := fun j l => by
    have heq : (fun z : R3 => K₁ z j l) = fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
      funext z; dsimp only [K₁]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₁_cd 0 j 0 l).add (hC₁_cd 1 j 1 l)).add (hC₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₂ z j l) := fun j l => by
    have heq : (fun z : R3 => K₂ z j l) = fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
      funext z; dsimp only [K₂]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₂_cd 0 j 0 l).add (hC₂_cd 1 j 1 l)).add (hC₂_cd 2 j 2 l)
  have hK₁_symm : ∀ z : R3, (K₁ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l
    dsimp only [K₁, Matrix.transpose_apply]; unfold christoffelTracePt3D
    simp only [Fin.sum_univ_three, (hH₁ z).2.2 _ l _ j]
  have hK₂_symm : ∀ z : R3, (K₂ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l
    dsimp only [K₂, Matrix.transpose_apply]; unfold christoffelTracePt3D
    simp only [Fin.sum_univ_three, (hH₂ z).2.2 _ l _ j]
  have hK₁_supp : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0 := fun z hz => by
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D
    simp [hsupp₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D
    simp [hsupp₂ z hz]
  have hK_eq : ∀ (z : R3) (j l : Fin 3), K₁ z j l = K₂ z j l :=
    kappa_harmonic_full_anisotropic_disjoint_patch_exact_uniqueness_3D
      hR0_pos hη_dir_pos hκ hθ₀ hK₁_cd hK₂_cd hK₁_symm hK₂_symm hK₁_supp hK₂_supp
      hgauge₁ hgauge₂ hcap_K_eq
  intro z i j k l
  have hrec₁ := (skewHooke4_eq_leviCivita_christoffelTrace_3D (hH₁ z) i j k l).2
  have hrec₂ := (skewHooke4_eq_leviCivita_christoffelTrace_3D (hH₂ z) i j k l).2
  have hKS_eq : (fun a b : Fin 3 =>
      christoffelTracePt3D (C₁ z) a b - christoffelTracePt3D (symHooke4Pt3D (C₁ z)) a b) =
      fun a b =>
      christoffelTracePt3D (C₂ z) a b - christoffelTracePt3D (symHooke4Pt3D (C₂ z)) a b := by
    ext a b
    have hs1 : symHooke4Pt3D (C₁ z) = symHooke4Pt3D (C₂ z) := by
      ext p q r s; exact hS4_eq z p q r s
    have hk_ab : christoffelTracePt3D (C₁ z) a b = christoffelTracePt3D (C₂ z) a b :=
      hK_eq z a b
    rw [hs1, hk_ab]
  rw [hrec₁, hrec₂, hS4_eq z i j k l, hKS_eq]

/-! ## Section 3: Non-Vacuous 6-Parameter Non-Cauchy Transverse-Traceless Hooke Witness
    (Zero Longitudinal qP Signal Everywhere, Sharp Upper Frobenius Ratio `12` Attained) -/

/-- **Non-Vacuous Pure Non-Cauchy Transverse-Traceless 3D Hooke Elasticity Witness:**
Constructs a smooth `C^∞_c(B(0, R_0))` Hooke stiffness field `W_wit : HookeField3D` such that:
1. `W_wit` satisfies all Hooke symmetries (`IsHookeTensorPt3D (W_wit z)`) and is supported in
   `closedBall 0 R_0`,
2. **Complete longitudinal qP invisibility:** `symHooke4Pt3D (W_wit z) ≡ 0` and
   `longitudinalQuarticPt3D (W_wit z) θ ≡ 0` in **every** direction `θ ∈ ℝ³`,
3. **Universal `κ`-harmonic Christoffel trace & sharp upper Frobenius ratio `12`:**
   `christoffelTracePt3D (W_wit z) = h_TT z` satisfies `IsKappaHarmonicGauge3D κ` for **every**
   `κ ∈ ℝ` (with `trace = 0`), attains the sharp upper Frobenius identity
   `∑_{i,j,k,l} (W_wit z i j k l)² = 12 ∑_{j,l} (christoffelTracePt3D (W_wit z) j l)²` everywhere,
   and is strictly non-zero (`∃ z i j k l, W_wit z i j k l ≠ 0`)! -/
theorem concrete_non_cauchy_transverse_traceless_hooke_witness_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ W_wit : HookeField3D,
      (∀ z : R3, IsHookeTensorPt3D (W_wit z)) ∧
      (∀ (m : ℕ) (i j k l : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => W_wit z i j k l)) ∧
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, W_wit z i j k l = 0) ∧
      (∀ (z : R3) (i j k l : Fin 3), symHooke4Pt3D (W_wit z) i j k l = 0) ∧
      (∀ (z θ : R3), longitudinalQuarticPt3D (W_wit z) θ = 0) ∧
      (∀ κ : ℝ, IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (W_wit z))) ∧
      (∀ z : R3,
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (W_wit z i j k l) ^ 2) =
          12 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (W_wit z) j l) ^ 2) ∧
      (∃ (z : R3) (i j k l : Fin 3), W_wit z i j k l ≠ 0) := by
  have h4R_core : 3 * R_0 ≤ 4 * R_Ω := by linarith
  obtain ⟨h_TT, _, _, _, _, _, _, _,
      hh_cd, hh_symm, hh_supp, hh_tr0, hh_gauge, _, hz02,
      _, _, _, _⟩ :=
    concrete_transverse_traceless_full_shear_witness_3D hR0_pos h4R_core hε_pos hε_le
  let W_wit : HookeField3D := fun z => reconstructSkewHooke4Pt3D (h_TT z)
  have hbij := fun z : R3 => reconstructSkewHooke4Pt3D_isHooke_and_trace_inverse_3D (hh_symm z)
  have hW_cd : ∀ (m : ℕ) (i j k l : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => W_wit z i j k l) := fun m i j k l => by
    dsimp only [W_wit]
    unfold reconstructSkewHooke4Pt3D
    have htr_cd : ContDiff ℝ ((m : ℕ) : ℕ∞)
        (fun z : R3 => (h_TT z 0 0 + h_TT z 1 1 + h_TT z 2 2) / 2) :=
      (((hh_cd m 0 0).add (hh_cd m 1 1)).add (hh_cd m 2 2)).div_const 2
    have hM_cd : ∀ a b : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞)
        (fun z : R3 =>
          (if a = b then (h_TT z 0 0 + h_TT z 1 1 + h_TT z 2 2) / 2 else 0) -
            h_TT z a b) := fun a b => by
      split_ifs
      · exact htr_cd.sub (hh_cd m a b)
      · exact contDiff_const.sub (hh_cd m a b)
    exact (contDiff_finsetSum3D Finset.univ fun a _ =>
      contDiff_finsetSum3D Finset.univ fun b _ =>
        contDiff_const.mul (hM_cd a b)).neg
  have hW_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, W_wit z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [W_wit]; rw [hh_supp z hz]
      unfold reconstructSkewHooke4Pt3D
      simp
  have hW_frob12 : ∀ z : R3,
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (W_wit z i j k l) ^ 2) =
        12 * ∑ j : Fin 3, ∑ l : Fin 3, (christoffelTracePt3D (W_wit z) j l) ^ 2 := fun z => by
    have hskew_eq : skewHooke4Pt3D (W_wit z) = W_wit z := by
      ext i j k l; unfold skewHooke4Pt3D; rw [(hbij z).2.1 i j k l, sub_zero]
    have hf : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (skewHooke4Pt3D (W_wit z) i j k l) ^ 2) =
        12 * (∑ j : Fin 3, ∑ l : Fin 3,
          (christoffelTracePt3D (skewHooke4Pt3D (W_wit z)) j l) ^ 2) -
          3 * (∑ j : Fin 3, christoffelTracePt3D (skewHooke4Pt3D (W_wit z)) j j) ^ 2 :=
      (skewHooke4_frobenius_sq_eq_christoffelTrace_3D (hbij z).1).1
    rw [hskew_eq] at hf
    have htr_K0 : (∑ j : Fin 3, christoffelTracePt3D (W_wit z) j j) = 0 := by
      dsimp only [W_wit]; rw [(hbij z).2.2]; exact hh_tr0 z
    rw [htr_K0, zero_pow two_ne_zero, mul_zero, sub_zero] at hf
    exact hf
  have hW_ne : ∃ (z : R3) (i j k l : Fin 3), W_wit z i j k l ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hz02
    by_contra hall0
    have h0 : ∀ i j k l : Fin 3, W_wit z₀ i j k l = 0 :=
      fun i j k l => Classical.not_not.mp fun hne => hall0 ⟨z₀, i, j, k, l, hne⟩
    have hK0 : christoffelTracePt3D (W_wit z₀) 0 2 = 0 := by
      unfold christoffelTracePt3D; simp [h0]
    dsimp only [W_wit] at hK0
    rw [(hbij z₀).2.2] at hK0
    exact hz₀ hK0
  refine ⟨W_wit, fun z => (hbij z).1, hW_cd, hW_supp, fun z => (hbij z).2.1, ?_, ?_, hW_frob12,
    hW_ne⟩
  · intro z θ
    rw [(longitudinalQuarticPt3D_skewHooke4_eq_zero (W_wit z) θ).2]
    unfold longitudinalQuarticPt3D
    dsimp only [W_wit]
    simp [(hbij z).2.1]
  · intro κ
    have hK_eq : (fun z : R3 => christoffelTracePt3D (W_wit z)) = h_TT :=
      funext fun z => (hbij z).2.2
    rw [hK_eq]; exact hh_gauge κ

end MathlibExt.Analysis.Scattering.HookeBianchiChristoffelElasticRigidity3D
