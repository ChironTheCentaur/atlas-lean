/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirAllSpins.Groups

/-!
# Level coefficients of the mixed Casimir solution in the Legendre basis

`mcB{n}_{p|m}{|d|} Δ ℓ δ` is the coefficient of the normalised spin-`ℓ + d` member `mixGhat ℓ a0 d`
at level `n` (`1 ≤ n ≤ 5`, `d ≡ n (mod 2)`, `|d| ≤ n`). It is defined by the Hogervorst–Rychkov
type recursion: the level-`(n + 1)` Casimir equation projected on `lgAsin (mixGhat ℓ a0 d)` is
`mkap1_p0 · B_{n,d} + (transfers of the lower levels) = 0`, and the pivot `mkap1_p0` is positive in
the unitary range (`mkap1_p0_pos_*`). The bracket identities `mcBrk*` are therefore definitional.

`mcR{n}` is the level-`n` diagonal ratio `∑_d B_{n,d}`; `mcRcl{n}` is its closed form (generated in
exact arithmetic, P40-B derive scripts); `mcRatioCl_*` check that the closed forms reproduce
`rpB1` … `rpB5` after the prefactor convolution.
-/

@[expose] public section

open BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## Transfer pivots -/

theorem mkap1_p0_pos_1_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_1_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_2_p2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_2_p0 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_2_m2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_3_p3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_3_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_3_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_3_m3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_4_p4 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_4_p2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_4_p0 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_4_m2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_4_m4 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_p5 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 5) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_p3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 3) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -1) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_m3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -3) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

theorem mkap1_p0_pos_5_m5 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    0 < mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -5) δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [mkap1_p0, casimir3d]
  nlinarith

/-! ## Level coefficients (recursive) -/

/-- Level-`1` coefficient of the spin-`ℓ + (1)` member (recursive definition). -/
def mcB1_p1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mkap2_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ

/-- Level-`1` coefficient of the spin-`ℓ + (-1)` member (recursive definition). -/
def mcB1_m1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mkap2_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ

/-- Level-`2` coefficient of the spin-`ℓ + (2)` member (recursive definition). -/
def mcB2_p2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB1_p1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap3_p2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ

/-- Level-`2` coefficient of the spin-`ℓ + (0)` member (recursive definition). -/
def mcB2_p0 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB1_p1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap3_p0 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ

/-- Level-`2` coefficient of the spin-`ℓ + (-2)` member (recursive definition). -/
def mcB2_m2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB1_m1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap3_m2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ

/-- Level-`3` coefficient of the spin-`ℓ + (3)` member (recursive definition). -/
def mcB3_p3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB2_p2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB1_p1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap4_p3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ

/-- Level-`3` coefficient of the spin-`ℓ + (1)` member (recursive definition). -/
def mcB3_p1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB2_p2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ

/-- Level-`3` coefficient of the spin-`ℓ + (-1)` member (recursive definition). -/
def mcB3_m1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB2_p0 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ

/-- Level-`3` coefficient of the spin-`ℓ + (-3)` member (recursive definition). -/
def mcB3_m3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB2_m2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_m3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ

/-- Level-`4` coefficient of the spin-`ℓ + (4)` member (recursive definition). -/
def mcB4_p4 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB3_p3 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB2_p2 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ

/-- Level-`4` coefficient of the spin-`ℓ + (2)` member (recursive definition). -/
def mcB4_p2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB3_p3 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB2_p2 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_p2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ

/-- Level-`4` coefficient of the spin-`ℓ + (0)` member (recursive definition). -/
def mcB4_p0 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB3_p1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB2_p2 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_p0 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ

/-- Level-`4` coefficient of the spin-`ℓ + (-2)` member (recursive definition). -/
def mcB4_m2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB3_m1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p0 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_m2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ

/-- Level-`4` coefficient of the spin-`ℓ + (-4)` member (recursive definition). -/
def mcB4_m4 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB3_m3 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_m2 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ

/-- Level-`5` coefficient of the spin-`ℓ + (5)` member (recursive definition). -/
def mcB5_p5 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_p4 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ +
      mcB3_p3 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB2_p2 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 5) δ

/-- Level-`5` coefficient of the spin-`ℓ + (3)` member (recursive definition). -/
def mcB5_p3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_p4 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ +
      mcB4_p2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ +
      mcB3_p3 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB2_p2 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap5_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap6_p3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 3) δ

/-- Level-`5` coefficient of the spin-`ℓ + (1)` member (recursive definition). -/
def mcB5_p1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_p2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ +
      mcB4_p0 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ +
      mcB3_p3 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB2_p2 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap5_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap5_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 1) δ

/-- Level-`5` coefficient of the spin-`ℓ + (-1)` member (recursive definition). -/
def mcB5_m1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_p0 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ +
      mcB4_m2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ +
      mcB3_p1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p2 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap5_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap5_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -1) δ

/-- Level-`5` coefficient of the spin-`ℓ + (-3)` member (recursive definition). -/
def mcB5_m3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_m2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ +
      mcB4_m4 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ +
      mcB3_m1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p0 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap5_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_m3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -3) δ

/-- Level-`5` coefficient of the spin-`ℓ + (-5)` member (recursive definition). -/
def mcB5_m5 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ :=
  -(mcB4_m4 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ +
      mcB3_m3 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_m2 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ) /
    mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -5) δ

/-! ## Brackets (definitional) -/

/-- The level-`2` Casimir equation projected on the spin-`ℓ + (1)` member. -/
theorem mcBrk2_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB1_p1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap2_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB1_p1, div_mul_cancel₀ _ (mkap1_p0_pos_1_p1 hℓ hΔ δ).ne']
  ring

/-- The level-`2` Casimir equation projected on the spin-`ℓ + (-1)` member. -/
theorem mcBrk2_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB1_m1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap2_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB1_m1, div_mul_cancel₀ _ (mkap1_p0_pos_1_m1 hℓ hΔ δ).ne']
  ring

/-- The level-`3` Casimir equation projected on the spin-`ℓ + (2)` member. -/
theorem mcBrk3_p2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_p2 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB1_p1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap3_p2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB2_p2, div_mul_cancel₀ _ (mkap1_p0_pos_2_p2 hℓ hΔ δ).ne']
  ring

/-- The level-`3` Casimir equation projected on the spin-`ℓ + (0)` member. -/
theorem mcBrk3_p0 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_p0 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap3_p0 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB2_p0, div_mul_cancel₀ _ (mkap1_p0_pos_2_p0 hℓ hΔ δ).ne']
  ring

/-- The level-`3` Casimir equation projected on the spin-`ℓ + (-2)` member. -/
theorem mcBrk3_m2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_m2 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap3_m2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB2_m2, div_mul_cancel₀ _ (mkap1_p0_pos_2_m2 hℓ hΔ δ).ne']
  ring

/-- The level-`4` Casimir equation projected on the spin-`ℓ + (3)` member. -/
theorem mcBrk4_p3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_p3 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB2_p2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB1_p1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap4_p3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB3_p3, div_mul_cancel₀ _ (mkap1_p0_pos_3_p3 hℓ hΔ δ).ne']
  ring

/-- The level-`4` Casimir equation projected on the spin-`ℓ + (1)` member. -/
theorem mcBrk4_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_p1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB2_p2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB3_p1, div_mul_cancel₀ _ (mkap1_p0_pos_3_p1 hℓ hΔ δ).ne']
  ring

/-- The level-`4` Casimir equation projected on the spin-`ℓ + (-1)` member. -/
theorem mcBrk4_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_m1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB2_p0 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB3_m1, div_mul_cancel₀ _ (mkap1_p0_pos_3_m1 hℓ hΔ δ).ne']
  ring

/-- The level-`4` Casimir equation projected on the spin-`ℓ + (-3)` member. -/
theorem mcBrk4_m3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_m3 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_m2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap4_m3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB3_m3, div_mul_cancel₀ _ (mkap1_p0_pos_3_m3 hℓ hΔ δ).ne']
  ring

/-- The level-`5` Casimir equation projected on the spin-`ℓ + (4)` member. -/
theorem mcBrk5_p4 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB4_p4 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ +
      mcB3_p3 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB2_p2 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ = 0 := by
  rw [mcB4_p4, div_mul_cancel₀ _ (mkap1_p0_pos_4_p4 hℓ hΔ δ).ne']
  ring

/-- The level-`5` Casimir equation projected on the spin-`ℓ + (2)` member. -/
theorem mcBrk5_p2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB4_p2 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ +
      mcB3_p3 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB2_p2 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_p2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB4_p2, div_mul_cancel₀ _ (mkap1_p0_pos_4_p2 hℓ hΔ δ).ne']
  ring

/-- The level-`5` Casimir equation projected on the spin-`ℓ + (0)` member. -/
theorem mcBrk5_p0 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB4_p0 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ +
      mcB3_p1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB2_p2 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_p0 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB4_p0, div_mul_cancel₀ _ (mkap1_p0_pos_4_p0 hℓ hΔ δ).ne']
  ring

/-- The level-`5` Casimir equation projected on the spin-`ℓ + (-2)` member. -/
theorem mcBrk5_m2 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB4_m2 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ +
      mcB3_m1 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p0 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap5_m2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB4_m2, div_mul_cancel₀ _ (mkap1_p0_pos_4_m2 hℓ hΔ δ).ne']
  ring

/-- The level-`5` Casimir equation projected on the spin-`ℓ + (-4)` member. -/
theorem mcBrk5_m4 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB4_m4 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ +
      mcB3_m3 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_m2 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ = 0 := by
  rw [mcB4_m4, div_mul_cancel₀ _ (mkap1_p0_pos_4_m4 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (5)` member. -/
theorem mcBrk6_p5 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_p5 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 5) δ +
      mcB4_p4 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ +
      mcB3_p3 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB2_p2 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ = 0 := by
  rw [mcB5_p5, div_mul_cancel₀ _ (mkap1_p0_pos_5_p5 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (3)` member. -/
theorem mcBrk6_p3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_p3 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 3) δ +
      mcB4_p4 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 4) δ +
      mcB4_p2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ +
      mcB3_p3 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB2_p2 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB1_p1 Δ ℓ δ * mkap5_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mkap6_p3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB5_p3, div_mul_cancel₀ _ (mkap1_p0_pos_5_p3 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (1)` member. -/
theorem mcBrk6_p1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_p1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + 1) δ +
      mcB4_p2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + 2) δ +
      mcB4_p0 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ +
      mcB3_p3 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 3) δ +
      mcB3_p1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB2_p2 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_p3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap5_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap5_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB5_p1, div_mul_cancel₀ _ (mkap1_p0_pos_5_p1 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (-1)` member. -/
theorem mcBrk6_m1 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_m1 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -1) δ +
      mcB4_p0 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) (ℓ : ℝ) δ +
      mcB4_m2 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ +
      mcB3_p1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + 1) δ +
      mcB3_m1 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap3_p2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p2 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ +
      mcB2_p0 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_p1 Δ ℓ δ * mkap5_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ +
      mcB1_m1 Δ ℓ δ * mkap5_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB5_m1, div_mul_cancel₀ _ (mkap1_p0_pos_5_m1 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (-3)` member. -/
theorem mcBrk6_m3 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_m3 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -3) δ +
      mcB4_m2 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -2) δ +
      mcB4_m4 Δ ℓ δ * mkap2_p1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ +
      mcB3_m1 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -1) δ +
      mcB3_m3 Δ ℓ δ * mkap3_p0 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_p0 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ +
      mcB2_m2 Δ ℓ δ * mkap4_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ +
      mcB1_m1 Δ ℓ δ * mkap5_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ +
      mkap6_m3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ = 0 := by
  rw [mcB5_m3, div_mul_cancel₀ _ (mkap1_p0_pos_5_m3 hℓ hΔ δ).ne']
  ring

/-- The level-`6` Casimir equation projected on the spin-`ℓ + (-5)` member. -/
theorem mcBrk6_m5 {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB5_m5 Δ ℓ δ * mkap1_p0 (casimir3d Δ ℓ) (Δ + 5) ((ℓ : ℝ) + -5) δ +
      mcB4_m4 Δ ℓ δ * mkap2_m1 (casimir3d Δ ℓ) (Δ + 4) ((ℓ : ℝ) + -4) δ +
      mcB3_m3 Δ ℓ δ * mkap3_m2 (casimir3d Δ ℓ) (Δ + 3) ((ℓ : ℝ) + -3) δ +
      mcB2_m2 Δ ℓ δ * mkap4_m3 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ = 0 := by
  rw [mcB5_m5, div_mul_cancel₀ _ (mkap1_p0_pos_5_m5 hℓ hΔ δ).ne']
  ring

/-! ## Diagonal ratios -/

/-- Level-`1` diagonal ratio: the sum of the level-`1` coefficients. -/
def mcR1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := mcB1_p1 Δ ℓ δ + mcB1_m1 Δ ℓ δ

/-- Level-`2` diagonal ratio: the sum of the level-`2` coefficients. -/
def mcR2 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := mcB2_p2 Δ ℓ δ + mcB2_p0 Δ ℓ δ + mcB2_m2 Δ ℓ δ

/-- Level-`3` diagonal ratio: the sum of the level-`3` coefficients. -/
def mcR3 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := mcB3_p3 Δ ℓ δ + mcB3_p1 Δ ℓ δ + mcB3_m1 Δ ℓ δ + mcB3_m3 Δ ℓ δ

/-- Level-`4` diagonal ratio: the sum of the level-`4` coefficients. -/
def mcR4 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := mcB4_p4 Δ ℓ δ + mcB4_p2 Δ ℓ δ + mcB4_p0 Δ ℓ δ + mcB4_m2 Δ ℓ δ + mcB4_m4 Δ ℓ δ

/-- Level-`5` diagonal ratio: the sum of the level-`5` coefficients. -/
def mcR5 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℝ := mcB5_p5 Δ ℓ δ + mcB5_p3 Δ ℓ δ + mcB5_p1 Δ ℓ δ + mcB5_m1 Δ ℓ δ + mcB5_m3 Δ ℓ δ + mcB5_m5 Δ ℓ δ

/-- Numerator of the closed level-`1` ratio. -/
def mcRclN1 (Δ L δ : ℝ) : ℝ :=
  -4*Δ^(2:ℕ)*δ - 2*Δ*δ^(2:ℕ) + 4*Δ*δ + 2*δ^(2:ℕ) + 4*δ*L^(2:ℕ) + 4*δ*L

/-- Denominator of the closed level-`1` ratio. -/
def mcRclD1 (Δ L : ℝ) : ℝ :=
  (-Δ + L + 1) * (Δ + L)

/-- Closed form of the level-`1` ratio `levelSum 1 / levelSum 0`. -/
def mcRcl1 (Δ L δ : ℝ) : ℝ := mcRclN1 Δ L δ / mcRclD1 Δ L

theorem mcRcl1_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcRcl1 Δ L δ * mcRclD1 Δ L = mcRclN1 Δ L δ := by
  have h : mcRclD1 Δ L ≠ 0 := by
    unfold mcRclD1
    exact (mul_ne_zero (ne_of_lt (by linarith)) (ne_of_gt (by linarith)))
  rw [mcRcl1, div_mul_cancel₀ _ h]

/-- Numerator of the closed level-`2` ratio. -/
def mcRclN2 (Δ L δ : ℝ) : ℝ :=
  16*Δ^(5:ℕ)*δ^(2:ℕ) + 3*Δ^(5:ℕ) + 16*Δ^(4:ℕ)*δ^(3:ℕ) - 4*Δ^(4:ℕ)*δ^(2:ℕ) - 4*Δ^(4:ℕ) + 4*Δ^(3:ℕ)*δ^(4:ℕ) - 8*Δ^(3:ℕ)*δ^(3:ℕ) - 32*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 32*Δ^(3:ℕ)*δ^(2:ℕ)*L - 24*Δ^(3:ℕ)*δ^(2:ℕ) - 6*Δ^(3:ℕ)*L^(2:ℕ) - 6*Δ^(3:ℕ)*L + Δ^(3:ℕ) - 4*Δ^(2:ℕ)*δ^(4:ℕ) - 16*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 16*Δ^(2:ℕ)*δ^(3:ℕ)*L - 16*Δ^(2:ℕ)*δ^(3:ℕ) + 12*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 12*Δ^(2:ℕ)*δ^(2:ℕ)*L + 12*Δ^(2:ℕ)*δ^(2:ℕ) + 6*Δ^(2:ℕ)*L^(2:ℕ) + 6*Δ^(2:ℕ)*L + 24*Δ*δ^(3:ℕ)*L^(2:ℕ) + 24*Δ*δ^(3:ℕ)*L + 8*Δ*δ^(3:ℕ) + 16*Δ*δ^(2:ℕ)*L^(4:ℕ) + 32*Δ*δ^(2:ℕ)*L^(3:ℕ) + 20*Δ*δ^(2:ℕ)*L^(2:ℕ) + 4*Δ*δ^(2:ℕ)*L + 3*Δ*L^(4:ℕ) + 6*Δ*L^(3:ℕ) + Δ*L^(2:ℕ) - 2*Δ*L - 8*δ^(3:ℕ)*L^(2:ℕ) - 8*δ^(3:ℕ)*L - 8*δ^(2:ℕ)*L^(4:ℕ) - 16*δ^(2:ℕ)*L^(3:ℕ) - 8*δ^(2:ℕ)*L^(2:ℕ) - 2*L^(4:ℕ) - 4*L^(3:ℕ) - 2*L^(2:ℕ)

/-- Denominator of the closed level-`2` ratio. -/
def mcRclD2 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1)

/-- Closed form of the level-`2` ratio `levelSum 2 / levelSum 0`. -/
def mcRcl2 (Δ L δ : ℝ) : ℝ := mcRclN2 Δ L δ / mcRclD2 Δ L

theorem mcRcl2_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcRcl2 Δ L δ * mcRclD2 Δ L = mcRclN2 Δ L δ := by
  have h : mcRclD2 Δ L ≠ 0 := by
    unfold mcRclD2
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcRcl2, div_mul_cancel₀ _ h]

/-- Numerator of the closed level-`3` ratio. -/
def mcRclN3 (Δ L δ : ℝ) : ℝ :=
  -64*Δ^(7:ℕ)*δ^(3:ℕ)/3 - 44*Δ^(7:ℕ)*δ/3 - 32*Δ^(6:ℕ)*δ^(4:ℕ) - 208*Δ^(6:ℕ)*δ^(3:ℕ)/3 - 10*Δ^(6:ℕ)*δ^(2:ℕ) - 80*Δ^(6:ℕ)*δ/3 - 16*Δ^(5:ℕ)*δ^(5:ℕ) - 88*Δ^(5:ℕ)*δ^(4:ℕ) + 64*Δ^(5:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 64*Δ^(5:ℕ)*δ^(3:ℕ)*L - 16*Δ^(5:ℕ)*δ^(3:ℕ)/3 - 8*Δ^(5:ℕ)*δ^(2:ℕ) + 44*Δ^(5:ℕ)*δ*L^(2:ℕ) + 44*Δ^(5:ℕ)*δ*L + 64*Δ^(5:ℕ)*δ/3 - 8*Δ^(4:ℕ)*δ^(6:ℕ)/3 - 32*Δ^(4:ℕ)*δ^(5:ℕ) + 64*Δ^(4:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 64*Δ^(4:ℕ)*δ^(4:ℕ)*L + 40*Δ^(4:ℕ)*δ^(4:ℕ)/3 + 128*Δ^(4:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 128*Δ^(4:ℕ)*δ^(3:ℕ)*L + 368*Δ^(4:ℕ)*δ^(3:ℕ)/3 + 20*Δ^(4:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 20*Δ^(4:ℕ)*δ^(2:ℕ)*L + 40*Δ^(4:ℕ)*δ^(2:ℕ)/3 + 44*Δ^(4:ℕ)*δ*L^(2:ℕ) + 44*Δ^(4:ℕ)*δ*L + 88*Δ^(4:ℕ)*δ/3 - 8*Δ^(3:ℕ)*δ^(6:ℕ)/3 + 16*Δ^(3:ℕ)*δ^(5:ℕ)*L^(2:ℕ) + 16*Δ^(3:ℕ)*δ^(5:ℕ)*L + 16*Δ^(3:ℕ)*δ^(5:ℕ) + 40*Δ^(3:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 40*Δ^(3:ℕ)*δ^(4:ℕ)*L + 376*Δ^(3:ℕ)*δ^(4:ℕ)/3 - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 128*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 80*Δ^(3:ℕ)*δ^(3:ℕ)/3 - 4*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 4*Δ^(3:ℕ)*δ^(2:ℕ)*L + 28*Δ^(3:ℕ)*δ^(2:ℕ)/3 - 44*Δ^(3:ℕ)*δ*L^(4:ℕ) - 88*Δ^(3:ℕ)*δ*L^(3:ℕ) - 56*Δ^(3:ℕ)*δ*L^(2:ℕ) - 12*Δ^(3:ℕ)*δ*L - 20*Δ^(3:ℕ)*δ/3 + 8*Δ^(2:ℕ)*δ^(6:ℕ)/3 - 16*Δ^(2:ℕ)*δ^(5:ℕ)*L^(2:ℕ) - 16*Δ^(2:ℕ)*δ^(5:ℕ)*L + 32*Δ^(2:ℕ)*δ^(5:ℕ) - 32*Δ^(2:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 64*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 128*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 96*Δ^(2:ℕ)*δ^(4:ℕ)*L + 56*Δ^(2:ℕ)*δ^(4:ℕ)/3 - 48*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 96*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 80*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 32*Δ^(2:ℕ)*δ^(3:ℕ)*L - 160*Δ^(2:ℕ)*δ^(3:ℕ)/3 - 10*Δ^(2:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 20*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 34*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 24*Δ^(2:ℕ)*δ^(2:ℕ)*L - 10*Δ^(2:ℕ)*δ^(2:ℕ)/3 - 8*Δ^(2:ℕ)*δ*L^(4:ℕ) - 16*Δ^(2:ℕ)*δ*L^(3:ℕ) - 36*Δ^(2:ℕ)*δ*L^(2:ℕ) - 28*Δ^(2:ℕ)*δ*L - 8*Δ^(2:ℕ)*δ/3 + 8*Δ*δ^(6:ℕ)/3 + 48*Δ*δ^(4:ℕ)*L^(4:ℕ) + 96*Δ*δ^(4:ℕ)*L^(3:ℕ) + 8*Δ*δ^(4:ℕ)*L^(2:ℕ) - 40*Δ*δ^(4:ℕ)*L - 112*Δ*δ^(4:ℕ)/3 + 64*Δ*δ^(3:ℕ)*L^(6:ℕ)/3 + 64*Δ*δ^(3:ℕ)*L^(5:ℕ) + 208*Δ*δ^(3:ℕ)*L^(4:ℕ)/3 + 32*Δ*δ^(3:ℕ)*L^(3:ℕ) - 80*Δ*δ^(3:ℕ)*L^(2:ℕ)/3 - 32*Δ*δ^(3:ℕ)*L + 12*Δ*δ^(2:ℕ)*L^(4:ℕ) + 24*Δ*δ^(2:ℕ)*L^(3:ℕ) + 16*Δ*δ^(2:ℕ)*L^(2:ℕ) + 4*Δ*δ^(2:ℕ)*L - 4*Δ*δ^(2:ℕ)/3 + 44*Δ*δ*L^(6:ℕ)/3 + 44*Δ*δ*L^(5:ℕ) + 104*Δ*δ*L^(4:ℕ)/3 - 4*Δ*δ*L^(3:ℕ) + 20*Δ*δ*L^(2:ℕ)/3 + 16*Δ*δ*L - 16*δ^(4:ℕ)*L^(4:ℕ) - 32*δ^(4:ℕ)*L^(3:ℕ) + 16*δ^(4:ℕ)*L^(2:ℕ) + 32*δ^(4:ℕ)*L - 32*δ^(3:ℕ)*L^(6:ℕ)/3 - 32*δ^(3:ℕ)*L^(5:ℕ) - 32*δ^(3:ℕ)*L^(4:ℕ)/3 + 32*δ^(3:ℕ)*L^(3:ℕ) + 64*δ^(3:ℕ)*L^(2:ℕ)/3 - 2*δ^(2:ℕ)*L^(4:ℕ) - 4*δ^(2:ℕ)*L^(3:ℕ) + 2*δ^(2:ℕ)*L^(2:ℕ) + 4*δ^(2:ℕ)*L - 28*δ*L^(6:ℕ)/3 - 28*δ*L^(5:ℕ) - 28*δ*L^(4:ℕ)/3 + 28*δ*L^(3:ℕ) + 56*δ*L^(2:ℕ)/3

/-- Denominator of the closed level-`3` ratio. -/
def mcRclD3 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2)

/-- Closed form of the level-`3` ratio `levelSum 3 / levelSum 0`. -/
def mcRcl3 (Δ L δ : ℝ) : ℝ := mcRclN3 Δ L δ / mcRclD3 Δ L

theorem mcRcl3_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcRcl3 Δ L δ * mcRclD3 Δ L = mcRclN3 Δ L δ := by
  have h : mcRclD3 Δ L ≠ 0 := by
    unfold mcRclD3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcRcl3, div_mul_cancel₀ _ h]

/-- Numerator of the closed level-`4` ratio. -/
def mcRclN4 (Δ L δ : ℝ) : ℝ :=
  128*Δ^(10:ℕ)*δ^(4:ℕ)/3 + 208*Δ^(10:ℕ)*δ^(2:ℕ)/3 + 15*Δ^(10:ℕ)/2 + 256*Δ^(9:ℕ)*δ^(5:ℕ)/3 + 1216*Δ^(9:ℕ)*δ^(4:ℕ)/3 + 272*Δ^(9:ℕ)*δ^(3:ℕ)/3 + 1604*Δ^(9:ℕ)*δ^(2:ℕ)/3 + 95*Δ^(9:ℕ)/2 + 64*Δ^(8:ℕ)*δ^(6:ℕ) + 2240*Δ^(8:ℕ)*δ^(5:ℕ)/3 - 512*Δ^(8:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 - 512*Δ^(8:ℕ)*δ^(4:ℕ)*L/3 + 1380*Δ^(8:ℕ)*δ^(4:ℕ) + 1768*Δ^(8:ℕ)*δ^(3:ℕ)/3 - 832*Δ^(8:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 - 832*Δ^(8:ℕ)*δ^(2:ℕ)*L/3 + 1328*Δ^(8:ℕ)*δ^(2:ℕ) - 30*Δ^(8:ℕ)*L^(2:ℕ) - 30*Δ^(8:ℕ)*L + 93*Δ^(8:ℕ) + 64*Δ^(7:ℕ)*δ^(7:ℕ)/3 + 496*Δ^(7:ℕ)*δ^(6:ℕ) - 256*Δ^(7:ℕ)*δ^(5:ℕ)*L^(2:ℕ) - 256*Δ^(7:ℕ)*δ^(5:ℕ)*L + 6688*Δ^(7:ℕ)*δ^(5:ℕ)/3 - 1216*Δ^(7:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 1216*Δ^(7:ℕ)*δ^(4:ℕ)*L + 1652*Δ^(7:ℕ)*δ^(4:ℕ) - 272*Δ^(7:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 272*Δ^(7:ℕ)*δ^(3:ℕ)*L + 3472*Δ^(7:ℕ)*δ^(3:ℕ)/3 - 1596*Δ^(7:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 1596*Δ^(7:ℕ)*δ^(2:ℕ)*L + 784*Δ^(7:ℕ)*δ^(2:ℕ) - 140*Δ^(7:ℕ)*L^(2:ℕ) - 140*Δ^(7:ℕ)*L + 23*Δ^(7:ℕ) + 8*Δ^(6:ℕ)*δ^(8:ℕ)/3 + 416*Δ^(6:ℕ)*δ^(7:ℕ)/3 - 128*Δ^(6:ℕ)*δ^(6:ℕ)*L^(2:ℕ) - 128*Δ^(6:ℕ)*δ^(6:ℕ)*L + 3776*Δ^(6:ℕ)*δ^(6:ℕ)/3 - 1408*Δ^(6:ℕ)*δ^(5:ℕ)*L^(2:ℕ) - 1408*Δ^(6:ℕ)*δ^(5:ℕ)*L + 6272*Δ^(6:ℕ)*δ^(5:ℕ)/3 + 256*Δ^(6:ℕ)*δ^(4:ℕ)*L^(4:ℕ) + 512*Δ^(6:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 2792*Δ^(6:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 3048*Δ^(6:ℕ)*δ^(4:ℕ)*L - 2524*Δ^(6:ℕ)*δ^(4:ℕ)/3 - 1112*Δ^(6:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 1112*Δ^(6:ℕ)*δ^(3:ℕ)*L + 944*Δ^(6:ℕ)*δ^(3:ℕ)/3 + 416*Δ^(6:ℕ)*δ^(2:ℕ)*L^(4:ℕ) + 832*Δ^(6:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 2700*Δ^(6:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 3116*Δ^(6:ℕ)*δ^(2:ℕ)*L - 1352*Δ^(6:ℕ)*δ^(2:ℕ) + 45*Δ^(6:ℕ)*L^(4:ℕ) + 90*Δ^(6:ℕ)*L^(3:ℕ) - 179*Δ^(6:ℕ)*L^(2:ℕ) - 224*Δ^(6:ℕ)*L - 209*Δ^(6:ℕ)/2 + 40*Δ^(5:ℕ)*δ^(8:ℕ)/3 - 64*Δ^(5:ℕ)*δ^(7:ℕ)*L^(2:ℕ)/3 - 64*Δ^(5:ℕ)*δ^(7:ℕ)*L/3 + 832*Δ^(5:ℕ)*δ^(7:ℕ)/3 - 464*Δ^(5:ℕ)*δ^(6:ℕ)*L^(2:ℕ) - 464*Δ^(5:ℕ)*δ^(6:ℕ)*L + 2656*Δ^(5:ℕ)*δ^(6:ℕ)/3 + 256*Δ^(5:ℕ)*δ^(5:ℕ)*L^(4:ℕ) + 512*Δ^(5:ℕ)*δ^(5:ℕ)*L^(3:ℕ) - 5632*Δ^(5:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 - 6400*Δ^(5:ℕ)*δ^(5:ℕ)*L/3 - 4928*Δ^(5:ℕ)*δ^(5:ℕ)/3 + 1216*Δ^(5:ℕ)*δ^(4:ℕ)*L^(4:ℕ) + 2432*Δ^(5:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 1712*Δ^(5:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 2928*Δ^(5:ℕ)*δ^(4:ℕ)*L - 9380*Δ^(5:ℕ)*δ^(4:ℕ)/3 + 272*Δ^(5:ℕ)*δ^(3:ℕ)*L^(4:ℕ) + 544*Δ^(5:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 2584*Δ^(5:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 - 3400*Δ^(5:ℕ)*δ^(3:ℕ)*L/3 - 3824*Δ^(5:ℕ)*δ^(3:ℕ)/3 + 1580*Δ^(5:ℕ)*δ^(2:ℕ)*L^(4:ℕ) + 3160*Δ^(5:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 472*Δ^(5:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 2052*Δ^(5:ℕ)*δ^(2:ℕ)*L - 1708*Δ^(5:ℕ)*δ^(2:ℕ) + 135*Δ^(5:ℕ)*L^(4:ℕ) + 270*Δ^(5:ℕ)*L^(3:ℕ) + 23*Δ^(5:ℕ)*L^(2:ℕ) - 112*Δ^(5:ℕ)*L - 153*Δ^(5:ℕ)/2 + 56*Δ^(4:ℕ)*δ^(8:ℕ)/3 - 32*Δ^(4:ℕ)*δ^(7:ℕ)*L^(2:ℕ) - 32*Δ^(4:ℕ)*δ^(7:ℕ)*L + 320*Δ^(4:ℕ)*δ^(7:ℕ)/3 + 64*Δ^(4:ℕ)*δ^(6:ℕ)*L^(4:ℕ) + 128*Δ^(4:ℕ)*δ^(6:ℕ)*L^(3:ℕ) - 176*Δ^(4:ℕ)*δ^(6:ℕ)*L^(2:ℕ) - 240*Δ^(4:ℕ)*δ^(6:ℕ)*L - 2752*Δ^(4:ℕ)*δ^(6:ℕ)/3 + 576*Δ^(4:ℕ)*δ^(5:ℕ)*L^(4:ℕ) + 1152*Δ^(4:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 768*Δ^(4:ℕ)*δ^(5:ℕ)*L^(2:ℕ) + 192*Δ^(4:ℕ)*δ^(5:ℕ)*L - 11200*Δ^(4:ℕ)*δ^(5:ℕ)/3 - 512*Δ^(4:ℕ)*δ^(4:ℕ)*L^(6:ℕ)/3 - 512*Δ^(4:ℕ)*δ^(4:ℕ)*L^(5:ℕ) + 4300*Δ^(4:ℕ)*δ^(4:ℕ)*L^(4:ℕ)/3 + 3720*Δ^(4:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 5044*Δ^(4:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 - 264*Δ^(4:ℕ)*δ^(4:ℕ)*L - 1104*Δ^(4:ℕ)*δ^(4:ℕ) + 456*Δ^(4:ℕ)*δ^(3:ℕ)*L^(4:ℕ) + 912*Δ^(4:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 1472*Δ^(4:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 1016*Δ^(4:ℕ)*δ^(3:ℕ)*L - 3448*Δ^(4:ℕ)*δ^(3:ℕ)/3 - 832*Δ^(4:ℕ)*δ^(2:ℕ)*L^(6:ℕ)/3 - 832*Δ^(4:ℕ)*δ^(2:ℕ)*L^(5:ℕ) + 4184*Δ^(4:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 + 4176*Δ^(4:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 8204*Δ^(4:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 + 508*Δ^(4:ℕ)*δ^(2:ℕ)*L - 424*Δ^(4:ℕ)*δ^(2:ℕ)/3 - 30*Δ^(4:ℕ)*L^(6:ℕ) - 90*Δ^(4:ℕ)*L^(5:ℕ) + 77*Δ^(4:ℕ)*L^(4:ℕ) + 304*Δ^(4:ℕ)*L^(3:ℕ) + 241*Δ^(4:ℕ)*L^(2:ℕ) + 74*Δ^(4:ℕ)*L + 4*Δ^(4:ℕ) - 8*Δ^(3:ℕ)*δ^(8:ℕ)/3 + 32*Δ^(3:ℕ)*δ^(7:ℕ)*L^(2:ℕ)/3 + 32*Δ^(3:ℕ)*δ^(7:ℕ)*L/3 - 704*Δ^(3:ℕ)*δ^(7:ℕ)/3 - 32*Δ^(3:ℕ)*δ^(6:ℕ)*L^(4:ℕ) - 64*Δ^(3:ℕ)*δ^(6:ℕ)*L^(3:ℕ) + 464*Δ^(3:ℕ)*δ^(6:ℕ)*L^(2:ℕ) + 496*Δ^(3:ℕ)*δ^(6:ℕ)*L - 4208*Δ^(3:ℕ)*δ^(6:ℕ)/3 - 256*Δ^(3:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 - 256*Δ^(3:ℕ)*δ^(5:ℕ)*L^(5:ℕ) - 1120*Δ^(3:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 320*Δ^(3:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 7840*Δ^(3:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 8192*Δ^(3:ℕ)*δ^(5:ℕ)*L/3 - 1056*Δ^(3:ℕ)*δ^(5:ℕ) - 1216*Δ^(3:ℕ)*δ^(4:ℕ)*L^(6:ℕ)/3 - 1216*Δ^(3:ℕ)*δ^(4:ℕ)*L^(5:ℕ) - 172*Δ^(3:ℕ)*δ^(4:ℕ)*L^(4:ℕ)/3 + 1912*Δ^(3:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 7532*Δ^(3:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 1352*Δ^(3:ℕ)*δ^(4:ℕ)*L + 1080*Δ^(3:ℕ)*δ^(4:ℕ) - 272*Δ^(3:ℕ)*δ^(3:ℕ)*L^(6:ℕ)/3 - 272*Δ^(3:ℕ)*δ^(3:ℕ)*L^(5:ℕ) - 992*Δ^(3:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 208*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 1784*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 5528*Δ^(3:ℕ)*δ^(3:ℕ)*L/3 - 112*Δ^(3:ℕ)*δ^(3:ℕ)/3 - 1532*Δ^(3:ℕ)*δ^(2:ℕ)*L^(6:ℕ)/3 - 1532*Δ^(3:ℕ)*δ^(2:ℕ)*L^(5:ℕ) - 1496*Δ^(3:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 + 1556*Δ^(3:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 6028*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 + 976*Δ^(3:ℕ)*δ^(2:ℕ)*L + 1168*Δ^(3:ℕ)*δ^(2:ℕ)/3 - 40*Δ^(3:ℕ)*L^(6:ℕ) - 120*Δ^(3:ℕ)*L^(5:ℕ) - 59*Δ^(3:ℕ)*L^(4:ℕ) + 82*Δ^(3:ℕ)*L^(3:ℕ) + 129*Δ^(3:ℕ)*L^(2:ℕ) + 68*Δ^(3:ℕ)*L + 6*Δ^(3:ℕ) - 64*Δ^(2:ℕ)*δ^(8:ℕ)/3 + 32*Δ^(2:ℕ)*δ^(7:ℕ)*L^(2:ℕ) + 32*Δ^(2:ℕ)*δ^(7:ℕ)*L - 736*Δ^(2:ℕ)*δ^(7:ℕ)/3 - 32*Δ^(2:ℕ)*δ^(6:ℕ)*L^(4:ℕ) - 64*Δ^(2:ℕ)*δ^(6:ℕ)*L^(3:ℕ) + 272*Δ^(2:ℕ)*δ^(6:ℕ)*L^(2:ℕ) + 304*Δ^(2:ℕ)*δ^(6:ℕ)*L - 1216*Δ^(2:ℕ)*δ^(6:ℕ)/3 + 256*Δ^(2:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 + 256*Δ^(2:ℕ)*δ^(5:ℕ)*L^(5:ℕ) - 1856*Δ^(2:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 1664*Δ^(2:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 1792*Δ^(2:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 1472*Δ^(2:ℕ)*δ^(5:ℕ)*L + 896*Δ^(2:ℕ)*δ^(5:ℕ) + 128*Δ^(2:ℕ)*δ^(4:ℕ)*L^(8:ℕ)/3 + 512*Δ^(2:ℕ)*δ^(4:ℕ)*L^(7:ℕ)/3 - 32*Δ^(2:ℕ)*δ^(4:ℕ)*L^(6:ℕ)/3 - 1888*Δ^(2:ℕ)*δ^(4:ℕ)*L^(5:ℕ)/3 - 3488*Δ^(2:ℕ)*δ^(4:ℕ)*L^(4:ℕ)/3 - 3232*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ)/3 + 2680*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 3896*Δ^(2:ℕ)*δ^(4:ℕ)*L/3 + 1568*Δ^(2:ℕ)*δ^(4:ℕ)/3 + 200*Δ^(2:ℕ)*δ^(3:ℕ)*L^(6:ℕ)/3 + 200*Δ^(2:ℕ)*δ^(3:ℕ)*L^(5:ℕ) - 1360*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 1240*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 1288*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 224*Δ^(2:ℕ)*δ^(3:ℕ)*L + 736*Δ^(2:ℕ)*δ^(3:ℕ)/3 + 208*Δ^(2:ℕ)*δ^(2:ℕ)*L^(8:ℕ)/3 + 832*Δ^(2:ℕ)*δ^(2:ℕ)*L^(7:ℕ)/3 - 4*Δ^(2:ℕ)*δ^(2:ℕ)*L^(6:ℕ)/3 - 2924*Δ^(2:ℕ)*δ^(2:ℕ)*L^(5:ℕ)/3 - 3748*Δ^(2:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 - 1652*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ)/3 - 328*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 - 128*Δ^(2:ℕ)*δ^(2:ℕ)*L/3 + 96*Δ^(2:ℕ)*δ^(2:ℕ) + 15*Δ^(2:ℕ)*L^(8:ℕ)/2 + 30*Δ^(2:ℕ)*L^(7:ℕ) + 11*Δ^(2:ℕ)*L^(6:ℕ) - 72*Δ^(2:ℕ)*L^(5:ℕ) - 193*Δ^(2:ℕ)*L^(4:ℕ)/2 - 38*Δ^(2:ℕ)*L^(3:ℕ) - 46*Δ^(2:ℕ)*L^(2:ℕ) - 44*Δ^(2:ℕ)*L - 32*Δ*δ^(8:ℕ)/3 + 32*Δ*δ^(7:ℕ)*L^(2:ℕ)/3 + 32*Δ*δ^(7:ℕ)*L/3 - 64*Δ*δ^(7:ℕ) + 32*Δ*δ^(6:ℕ)*L^(2:ℕ) + 32*Δ*δ^(6:ℕ)*L + 64*Δ*δ^(6:ℕ)/3 + 64*Δ*δ^(5:ℕ)*L^(6:ℕ)/3 + 64*Δ*δ^(5:ℕ)*L^(5:ℕ) + 160*Δ*δ^(5:ℕ)*L^(4:ℕ)/3 - 352*Δ*δ^(5:ℕ)*L^(2:ℕ) - 1024*Δ*δ^(5:ℕ)*L/3 + 384*Δ*δ^(5:ℕ) + 352*Δ*δ^(4:ℕ)*L^(6:ℕ)/3 + 352*Δ*δ^(4:ℕ)*L^(5:ℕ) - 704*Δ*δ^(4:ℕ)*L^(4:ℕ)/3 - 1056*Δ*δ^(4:ℕ)*L^(3:ℕ) - 656*Δ*δ^(4:ℕ)*L^(2:ℕ)/3 + 368*Δ*δ^(4:ℕ)*L - 32*Δ*δ^(4:ℕ)/3 + 104*Δ*δ^(3:ℕ)*L^(6:ℕ)/3 + 104*Δ*δ^(3:ℕ)*L^(5:ℕ) + 8*Δ*δ^(3:ℕ)*L^(4:ℕ)/3 - 168*Δ*δ^(3:ℕ)*L^(3:ℕ) - 1616*Δ*δ^(3:ℕ)*L^(2:ℕ)/3 - 1312*Δ*δ^(3:ℕ)*L/3 + 64*Δ*δ^(3:ℕ) - 8*Δ*δ^(2:ℕ)*L^(8:ℕ) - 32*Δ*δ^(2:ℕ)*L^(7:ℕ) + 560*Δ*δ^(2:ℕ)*L^(6:ℕ)/3 + 672*Δ*δ^(2:ℕ)*L^(5:ℕ) + 248*Δ*δ^(2:ℕ)*L^(4:ℕ)/3 - 992*Δ*δ^(2:ℕ)*L^(3:ℕ) - 2320*Δ*δ^(2:ℕ)*L^(2:ℕ)/3 - 160*Δ*δ^(2:ℕ)*L - 5*Δ*L^(8:ℕ)/2 - 10*Δ*L^(7:ℕ) + 13*Δ*L^(6:ℕ) + 74*Δ*L^(5:ℕ) + 47*Δ*L^(4:ℕ)/2 - 88*Δ*L^(3:ℕ) - 82*Δ*L^(2:ℕ) - 24*Δ*L - 64*δ^(5:ℕ)*L^(6:ℕ)/3 - 64*δ^(5:ℕ)*L^(5:ℕ) + 320*δ^(5:ℕ)*L^(4:ℕ)/3 + 320*δ^(5:ℕ)*L^(3:ℕ) - 256*δ^(5:ℕ)*L^(2:ℕ)/3 - 256*δ^(5:ℕ)*L - 32*δ^(4:ℕ)*L^(8:ℕ)/3 - 128*δ^(4:ℕ)*L^(7:ℕ)/3 + 64*δ^(4:ℕ)*L^(6:ℕ)/3 + 640*δ^(4:ℕ)*L^(5:ℕ)/3 + 352*δ^(4:ℕ)*L^(4:ℕ)/3 - 512*δ^(4:ℕ)*L^(3:ℕ)/3 - 128*δ^(4:ℕ)*L^(2:ℕ) - 32*δ^(3:ℕ)*L^(6:ℕ)/3 - 32*δ^(3:ℕ)*L^(5:ℕ) + 160*δ^(3:ℕ)*L^(4:ℕ)/3 + 160*δ^(3:ℕ)*L^(3:ℕ) - 128*δ^(3:ℕ)*L^(2:ℕ)/3 - 128*δ^(3:ℕ)*L - 64*δ^(2:ℕ)*L^(8:ℕ)/3 - 256*δ^(2:ℕ)*L^(7:ℕ)/3 + 128*δ^(2:ℕ)*L^(6:ℕ)/3 + 1280*δ^(2:ℕ)*L^(5:ℕ)/3 + 704*δ^(2:ℕ)*L^(4:ℕ)/3 - 1024*δ^(2:ℕ)*L^(3:ℕ)/3 - 256*δ^(2:ℕ)*L^(2:ℕ) - 2*L^(8:ℕ) - 8*L^(7:ℕ) + 4*L^(6:ℕ) + 40*L^(5:ℕ) + 22*L^(4:ℕ) - 32*L^(3:ℕ) - 24*L^(2:ℕ)

/-- Denominator of the closed level-`4` ratio. -/
def mcRclD4 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (2*Δ + 1) * (-Δ + L - 2) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2) * (Δ + L + 3)

/-- Closed form of the level-`4` ratio `levelSum 4 / levelSum 0`. -/
def mcRcl4 (Δ L δ : ℝ) : ℝ := mcRclN4 Δ L δ / mcRclD4 Δ L

theorem mcRcl4_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcRcl4 Δ L δ * mcRclD4 Δ L = mcRclN4 Δ L δ := by
  have h : mcRclD4 Δ L ≠ 0 := by
    unfold mcRclD4
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcRcl4, div_mul_cancel₀ _ h]

/-- Numerator of the closed level-`5` ratio. -/
def mcRclN5 (Δ L δ : ℝ) : ℝ :=
  -512*Δ^(12:ℕ)*δ^(5:ℕ)/15 - 320*Δ^(12:ℕ)*δ^(3:ℕ)/3 - 206*Δ^(12:ℕ)*δ/5 - 256*Δ^(11:ℕ)*δ^(6:ℕ)/3 - 1792*Δ^(11:ℕ)*δ^(5:ℕ)/3 - 608*Δ^(11:ℕ)*δ^(4:ℕ)/3 - 4912*Δ^(11:ℕ)*δ^(3:ℕ)/3 - 35*Δ^(11:ℕ)*δ^(2:ℕ) - 1684*Δ^(11:ℕ)*δ/3 - 256*Δ^(10:ℕ)*δ^(7:ℕ)/3 - 1408*Δ^(10:ℕ)*δ^(6:ℕ) + 512*Δ^(10:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 512*Δ^(10:ℕ)*δ^(5:ℕ)*L/3 - 65552*Δ^(10:ℕ)*δ^(5:ℕ)/15 - 2824*Δ^(10:ℕ)*δ^(4:ℕ) + 1600*Δ^(10:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 1600*Δ^(10:ℕ)*δ^(3:ℕ)*L/3 - 9920*Δ^(10:ℕ)*δ^(3:ℕ) - 406*Δ^(10:ℕ)*δ^(2:ℕ) + 206*Δ^(10:ℕ)*δ*L^(2:ℕ) + 206*Δ^(10:ℕ)*δ*L - 44618*Δ^(10:ℕ)*δ/15 - 128*Δ^(9:ℕ)*δ^(8:ℕ)/3 - 3904*Δ^(9:ℕ)*δ^(7:ℕ)/3 + 1024*Δ^(9:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 + 1024*Δ^(9:ℕ)*δ^(6:ℕ)*L/3 - 28024*Δ^(9:ℕ)*δ^(6:ℕ)/3 + 7168*Δ^(9:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 7168*Δ^(9:ℕ)*δ^(5:ℕ)*L/3 - 16816*Δ^(9:ℕ)*δ^(5:ℕ) + 2432*Δ^(9:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 2432*Δ^(9:ℕ)*δ^(4:ℕ)*L/3 - 15248*Δ^(9:ℕ)*δ^(4:ℕ) + 19616*Δ^(9:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 19616*Δ^(9:ℕ)*δ^(3:ℕ)*L/3 - 29200*Δ^(9:ℕ)*δ^(3:ℕ) + 140*Δ^(9:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 140*Δ^(9:ℕ)*δ^(2:ℕ)*L - 1787*Δ^(9:ℕ)*δ^(2:ℕ) + 2234*Δ^(9:ℕ)*δ*L^(2:ℕ) + 2234*Δ^(9:ℕ)*δ*L - 22388*Δ^(9:ℕ)*δ/3 - 32*Δ^(8:ℕ)*δ^(9:ℕ)/3 - 1760*Δ^(8:ℕ)*δ^(8:ℕ)/3 + 256*Δ^(8:ℕ)*δ^(7:ℕ)*L^(2:ℕ) + 256*Δ^(8:ℕ)*δ^(7:ℕ)*L - 23488*Δ^(8:ℕ)*δ^(7:ℕ)/3 + 12416*Δ^(8:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 + 12416*Δ^(8:ℕ)*δ^(6:ℕ)*L/3 - 31008*Δ^(8:ℕ)*δ^(6:ℕ) - 1024*Δ^(8:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 2048*Δ^(8:ℕ)*δ^(5:ℕ)*L^(3:ℕ)/3 + 13392*Δ^(8:ℕ)*δ^(5:ℕ)*L^(2:ℕ) + 41200*Δ^(8:ℕ)*δ^(5:ℕ)*L/3 - 510016*Δ^(8:ℕ)*δ^(5:ℕ)/15 + 24952*Δ^(8:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 24952*Δ^(8:ℕ)*δ^(4:ℕ)*L/3 - 38936*Δ^(8:ℕ)*δ^(4:ℕ) - 3200*Δ^(8:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 6400*Δ^(8:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 + 91808*Δ^(8:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 95008*Δ^(8:ℕ)*δ^(3:ℕ)*L/3 - 38080*Δ^(8:ℕ)*δ^(3:ℕ) + 1204*Δ^(8:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 1204*Δ^(8:ℕ)*δ^(2:ℕ)*L - 10474*Δ^(8:ℕ)*δ^(2:ℕ)/3 - 412*Δ^(8:ℕ)*δ*L^(4:ℕ) - 824*Δ^(8:ℕ)*δ*L^(3:ℕ) + 27460*Δ^(8:ℕ)*δ*L^(2:ℕ)/3 + 28696*Δ^(8:ℕ)*δ*L/3 - 114374*Δ^(8:ℕ)*δ/15 - 16*Δ^(7:ℕ)*δ^(10:ℕ)/15 - 128*Δ^(7:ℕ)*δ^(9:ℕ) + 256*Δ^(7:ℕ)*δ^(8:ℕ)*L^(2:ℕ)/3 + 256*Δ^(7:ℕ)*δ^(8:ℕ)*L/3 - 9344*Δ^(7:ℕ)*δ^(8:ℕ)/3 + 2560*Δ^(7:ℕ)*δ^(7:ℕ)*L^(2:ℕ) + 2560*Δ^(7:ℕ)*δ^(7:ℕ)*L - 68992*Δ^(7:ℕ)*δ^(7:ℕ)/3 - 512*Δ^(7:ℕ)*δ^(6:ℕ)*L^(4:ℕ) - 1024*Δ^(7:ℕ)*δ^(6:ℕ)*L^(3:ℕ) + 55600*Δ^(7:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 + 57136*Δ^(7:ℕ)*δ^(6:ℕ)*L/3 - 247336*Δ^(7:ℕ)*δ^(6:ℕ)/5 - 3584*Δ^(7:ℕ)*δ^(5:ℕ)*L^(4:ℕ) - 7168*Δ^(7:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 111200*Δ^(7:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 121952*Δ^(7:ℕ)*δ^(5:ℕ)*L/3 - 25568*Δ^(7:ℕ)*δ^(5:ℕ) - 1216*Δ^(7:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 2432*Δ^(7:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 91912*Δ^(7:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 95560*Δ^(7:ℕ)*δ^(4:ℕ)*L/3 - 122944*Δ^(7:ℕ)*δ^(4:ℕ)/3 - 29344*Δ^(7:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 58688*Δ^(7:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 + 198688*Δ^(7:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 228032*Δ^(7:ℕ)*δ^(3:ℕ)*L/3 + 1168*Δ^(7:ℕ)*δ^(3:ℕ) - 210*Δ^(7:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 420*Δ^(7:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 3574*Δ^(7:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 3784*Δ^(7:ℕ)*δ^(2:ℕ)*L - 30011*Δ^(7:ℕ)*δ^(2:ℕ)/15 - 9968*Δ^(7:ℕ)*δ*L^(4:ℕ)/3 - 19936*Δ^(7:ℕ)*δ*L^(3:ℕ)/3 + 16884*Δ^(7:ℕ)*δ*L^(2:ℕ) + 60620*Δ^(7:ℕ)*δ*L/3 + 7252*Δ^(7:ℕ)*δ/3 - 32*Δ^(6:ℕ)*δ^(10:ℕ)/3 + 32*Δ^(6:ℕ)*δ^(9:ℕ)*L^(2:ℕ)/3 + 32*Δ^(6:ℕ)*δ^(9:ℕ)*L/3 - 576*Δ^(6:ℕ)*δ^(9:ℕ) + 1952*Δ^(6:ℕ)*δ^(8:ℕ)*L^(2:ℕ)/3 + 1952*Δ^(6:ℕ)*δ^(8:ℕ)*L/3 - 7808*Δ^(6:ℕ)*δ^(8:ℕ) - 256*Δ^(6:ℕ)*δ^(7:ℕ)*L^(4:ℕ) - 512*Δ^(6:ℕ)*δ^(7:ℕ)*L^(3:ℕ) + 26240*Δ^(6:ℕ)*δ^(7:ℕ)*L^(2:ℕ)/3 + 27008*Δ^(6:ℕ)*δ^(7:ℕ)*L/3 - 93056*Δ^(6:ℕ)*δ^(7:ℕ)/3 - 3968*Δ^(6:ℕ)*δ^(6:ℕ)*L^(4:ℕ) - 7936*Δ^(6:ℕ)*δ^(6:ℕ)*L^(3:ℕ) + 106928*Δ^(6:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 + 118832*Δ^(6:ℕ)*δ^(6:ℕ)*L/3 - 16496*Δ^(6:ℕ)*δ^(6:ℕ) + 1024*Δ^(6:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 + 1024*Δ^(6:ℕ)*δ^(5:ℕ)*L^(5:ℕ) - 41840*Δ^(6:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 29600*Δ^(6:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 144016*Δ^(6:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 62976*Δ^(6:ℕ)*δ^(5:ℕ)*L + 373424*Δ^(6:ℕ)*δ^(5:ℕ)/15 - 8008*Δ^(6:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 16016*Δ^(6:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 130616*Δ^(6:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 154640*Δ^(6:ℕ)*δ^(4:ℕ)*L/3 + 33656*Δ^(6:ℕ)*δ^(4:ℕ)/3 + 3200*Δ^(6:ℕ)*δ^(3:ℕ)*L^(6:ℕ)/3 + 3200*Δ^(6:ℕ)*δ^(3:ℕ)*L^(5:ℕ) - 32256*Δ^(6:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 209536*Δ^(6:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 + 161920*Δ^(6:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 268288*Δ^(6:ℕ)*δ^(3:ℕ)*L/3 + 169280*Δ^(6:ℕ)*δ^(3:ℕ)/3 - 1176*Δ^(6:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 2352*Δ^(6:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 3496*Δ^(6:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 4672*Δ^(6:ℕ)*δ^(2:ℕ)*L + 2854*Δ^(6:ℕ)*δ^(2:ℕ) + 412*Δ^(6:ℕ)*δ*L^(6:ℕ) + 1236*Δ^(6:ℕ)*δ*L^(5:ℕ) - 28804*Δ^(6:ℕ)*δ*L^(4:ℕ)/3 - 63788*Δ^(6:ℕ)*δ*L^(3:ℕ)/3 + 9862*Δ^(6:ℕ)*δ*L^(2:ℕ) + 62098*Δ^(6:ℕ)*δ*L/3 + 166546*Δ^(6:ℕ)*δ/15 - 192*Δ^(5:ℕ)*δ^(10:ℕ)/5 + 160*Δ^(5:ℕ)*δ^(9:ℕ)*L^(2:ℕ)/3 + 160*Δ^(5:ℕ)*δ^(9:ℕ)*L/3 - 1152*Δ^(5:ℕ)*δ^(9:ℕ) - 128*Δ^(5:ℕ)*δ^(8:ℕ)*L^(4:ℕ)/3 - 256*Δ^(5:ℕ)*δ^(8:ℕ)*L^(3:ℕ)/3 + 4576*Δ^(5:ℕ)*δ^(8:ℕ)*L^(2:ℕ)/3 + 1568*Δ^(5:ℕ)*δ^(8:ℕ)*L - 24640*Δ^(5:ℕ)*δ^(8:ℕ)/3 - 1216*Δ^(5:ℕ)*δ^(7:ℕ)*L^(4:ℕ) - 2432*Δ^(5:ℕ)*δ^(7:ℕ)*L^(3:ℕ) + 31936*Δ^(5:ℕ)*δ^(7:ℕ)*L^(2:ℕ)/3 + 35584*Δ^(5:ℕ)*δ^(7:ℕ)*L/3 - 15424*Δ^(5:ℕ)*δ^(7:ℕ)/3 + 1024*Δ^(5:ℕ)*δ^(6:ℕ)*L^(6:ℕ)/3 + 1024*Δ^(5:ℕ)*δ^(6:ℕ)*L^(5:ℕ) - 27064*Δ^(5:ℕ)*δ^(6:ℕ)*L^(4:ℕ)/3 - 59248*Δ^(5:ℕ)*δ^(6:ℕ)*L^(3:ℕ)/3 + 18200*Δ^(5:ℕ)*δ^(6:ℕ)*L^(2:ℕ) + 84736*Δ^(5:ℕ)*δ^(6:ℕ)*L/3 + 835352*Δ^(5:ℕ)*δ^(6:ℕ)/15 + 7168*Δ^(5:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 + 7168*Δ^(5:ℕ)*δ^(5:ℕ)*L^(5:ℕ) - 70544*Δ^(5:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 58976*Δ^(5:ℕ)*δ^(5:ℕ)*L^(3:ℕ) + 28624*Δ^(5:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 + 40224*Δ^(5:ℕ)*δ^(5:ℕ)*L + 167152*Δ^(5:ℕ)*δ^(5:ℕ)/3 + 2432*Δ^(5:ℕ)*δ^(4:ℕ)*L^(6:ℕ)/3 + 2432*Δ^(5:ℕ)*δ^(4:ℕ)*L^(5:ℕ) - 15456*Δ^(5:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 104896*Δ^(5:ℕ)*δ^(4:ℕ)*L^(3:ℕ)/3 - 15152*Δ^(5:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 + 38512*Δ^(5:ℕ)*δ^(4:ℕ)*L/3 + 184208*Δ^(5:ℕ)*δ^(4:ℕ)/3 + 19456*Δ^(5:ℕ)*δ^(3:ℕ)*L^(6:ℕ)/3 + 19456*Δ^(5:ℕ)*δ^(3:ℕ)*L^(5:ℕ) - 44224*Δ^(5:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 362624*Δ^(5:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 - 88480*Δ^(5:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 + 102560*Δ^(5:ℕ)*δ^(3:ℕ)*L/3 + 137200*Δ^(5:ℕ)*δ^(3:ℕ)/3 + 140*Δ^(5:ℕ)*δ^(2:ℕ)*L^(6:ℕ) + 420*Δ^(5:ℕ)*δ^(2:ℕ)*L^(5:ℕ) - 1764*Δ^(5:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 4228*Δ^(5:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 8684*Δ^(5:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 - 2132*Δ^(5:ℕ)*δ^(2:ℕ)*L/3 + 66569*Δ^(5:ℕ)*δ^(2:ℕ)/15 + 6532*Δ^(5:ℕ)*δ*L^(6:ℕ)/3 + 6532*Δ^(5:ℕ)*δ*L^(5:ℕ) - 33388*Δ^(5:ℕ)*δ*L^(4:ℕ)/3 - 99436*Δ^(5:ℕ)*δ*L^(3:ℕ)/3 - 36362*Δ^(5:ℕ)*δ*L^(2:ℕ)/3 + 16622*Δ^(5:ℕ)*δ*L/3 + 19268*Δ^(5:ℕ)*δ/3 - 160*Δ^(4:ℕ)*δ^(10:ℕ)/3 + 224*Δ^(4:ℕ)*δ^(9:ℕ)*L^(2:ℕ)/3 + 224*Δ^(4:ℕ)*δ^(9:ℕ)*L/3 - 736*Δ^(4:ℕ)*δ^(9:ℕ) - 64*Δ^(4:ℕ)*δ^(8:ℕ)*L^(4:ℕ) - 128*Δ^(4:ℕ)*δ^(8:ℕ)*L^(3:ℕ) + 864*Δ^(4:ℕ)*δ^(8:ℕ)*L^(2:ℕ) + 928*Δ^(4:ℕ)*δ^(8:ℕ)*L + 3680*Δ^(4:ℕ)*δ^(8:ℕ)/3 + 256*Δ^(4:ℕ)*δ^(7:ℕ)*L^(6:ℕ)/3 + 256*Δ^(4:ℕ)*δ^(7:ℕ)*L^(5:ℕ) - 2624*Δ^(4:ℕ)*δ^(7:ℕ)*L^(4:ℕ)/3 - 2176*Δ^(4:ℕ)*δ^(7:ℕ)*L^(3:ℕ) - 1984*Δ^(4:ℕ)*δ^(7:ℕ)*L^(2:ℕ) - 2560*Δ^(4:ℕ)*δ^(7:ℕ)*L/3 + 97088*Δ^(4:ℕ)*δ^(7:ℕ)/3 + 1152*Δ^(4:ℕ)*δ^(6:ℕ)*L^(6:ℕ) + 3456*Δ^(4:ℕ)*δ^(6:ℕ)*L^(5:ℕ) - 9104*Δ^(4:ℕ)*δ^(6:ℕ)*L^(4:ℕ)/3 - 35488*Δ^(4:ℕ)*δ^(6:ℕ)*L^(3:ℕ)/3 - 30976*Δ^(4:ℕ)*δ^(6:ℕ)*L^(2:ℕ) - 73456*Δ^(4:ℕ)*δ^(6:ℕ)*L/3 + 66208*Δ^(4:ℕ)*δ^(6:ℕ) - 512*Δ^(4:ℕ)*δ^(5:ℕ)*L^(8:ℕ)/3 - 2048*Δ^(4:ℕ)*δ^(5:ℕ)*L^(7:ℕ)/3 + 15568*Δ^(4:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 + 53872*Δ^(4:ℕ)*δ^(5:ℕ)*L^(5:ℕ)/3 - 34496*Δ^(4:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 161168*Δ^(4:ℕ)*δ^(5:ℕ)*L^(3:ℕ)/3 - 134048*Δ^(4:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 - 44144*Δ^(4:ℕ)*δ^(5:ℕ)*L/3 + 304928*Δ^(4:ℕ)*δ^(5:ℕ)/15 + 2360*Δ^(4:ℕ)*δ^(4:ℕ)*L^(6:ℕ) + 7080*Δ^(4:ℕ)*δ^(4:ℕ)*L^(5:ℕ) - 4760*Δ^(4:ℕ)*δ^(4:ℕ)*L^(4:ℕ)/3 - 44920*Δ^(4:ℕ)*δ^(4:ℕ)*L^(3:ℕ)/3 - 69864*Δ^(4:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 183592*Δ^(4:ℕ)*δ^(4:ℕ)*L/3 + 123208*Δ^(4:ℕ)*δ^(4:ℕ)/3 - 1600*Δ^(4:ℕ)*δ^(3:ℕ)*L^(8:ℕ)/3 - 6400*Δ^(4:ℕ)*δ^(3:ℕ)*L^(7:ℕ)/3 + 12352*Δ^(4:ℕ)*δ^(3:ℕ)*L^(6:ℕ) + 133568*Δ^(4:ℕ)*δ^(3:ℕ)*L^(5:ℕ)/3 - 30464*Δ^(4:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 291008*Δ^(4:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 - 241120*Δ^(4:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 - 24096*Δ^(4:ℕ)*δ^(3:ℕ)*L - 4480*Δ^(4:ℕ)*δ^(3:ℕ) + 364*Δ^(4:ℕ)*δ^(2:ℕ)*L^(6:ℕ) + 1092*Δ^(4:ℕ)*δ^(2:ℕ)*L^(5:ℕ) + 1240*Δ^(4:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 - 2980*Δ^(4:ℕ)*δ^(2:ℕ)*L^(3:ℕ)/3 - 7808*Δ^(4:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 21388*Δ^(4:ℕ)*δ^(2:ℕ)*L/3 + 4354*Δ^(4:ℕ)*δ^(2:ℕ)/3 - 206*Δ^(4:ℕ)*δ*L^(8:ℕ) - 824*Δ^(4:ℕ)*δ*L^(7:ℕ) + 10888*Δ^(4:ℕ)*δ*L^(6:ℕ)/3 + 13772*Δ^(4:ℕ)*δ*L^(5:ℕ) - 230*Δ^(4:ℕ)*δ*L^(4:ℕ) - 73124*Δ^(4:ℕ)*δ*L^(3:ℕ)/3 - 65144*Δ^(4:ℕ)*δ*L^(2:ℕ)/3 - 21284*Δ^(4:ℕ)*δ*L/3 - 1736*Δ^(4:ℕ)*δ/5 + 16*Δ^(3:ℕ)*δ^(10:ℕ)/15 - 32*Δ^(3:ℕ)*δ^(9:ℕ)*L^(2:ℕ)/3 - 32*Δ^(3:ℕ)*δ^(9:ℕ)*L/3 + 768*Δ^(3:ℕ)*δ^(9:ℕ) + 64*Δ^(3:ℕ)*δ^(8:ℕ)*L^(4:ℕ)/3 + 128*Δ^(3:ℕ)*δ^(8:ℕ)*L^(3:ℕ)/3 - 1120*Δ^(3:ℕ)*δ^(8:ℕ)*L^(2:ℕ) - 3424*Δ^(3:ℕ)*δ^(8:ℕ)*L/3 + 29504*Δ^(3:ℕ)*δ^(8:ℕ)/3 - 128*Δ^(3:ℕ)*δ^(7:ℕ)*L^(6:ℕ)/3 - 128*Δ^(3:ℕ)*δ^(7:ℕ)*L^(5:ℕ) + 3904*Δ^(3:ℕ)*δ^(7:ℕ)*L^(4:ℕ)/3 + 2816*Δ^(3:ℕ)*δ^(7:ℕ)*L^(3:ℕ) - 36160*Δ^(3:ℕ)*δ^(7:ℕ)*L^(2:ℕ)/3 - 40448*Δ^(3:ℕ)*δ^(7:ℕ)*L/3 + 30464*Δ^(3:ℕ)*δ^(7:ℕ) - 256*Δ^(3:ℕ)*δ^(6:ℕ)*L^(8:ℕ)/3 - 1024*Δ^(3:ℕ)*δ^(6:ℕ)*L^(7:ℕ)/3 - 192*Δ^(3:ℕ)*δ^(6:ℕ)*L^(6:ℕ) + 1856*Δ^(3:ℕ)*δ^(6:ℕ)*L^(5:ℕ)/3 + 11360*Δ^(3:ℕ)*δ^(6:ℕ)*L^(4:ℕ) + 63872*Δ^(3:ℕ)*δ^(6:ℕ)*L^(3:ℕ)/3 - 123872*Δ^(3:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 - 51776*Δ^(3:ℕ)*δ^(6:ℕ)*L + 138488*Δ^(3:ℕ)*δ^(6:ℕ)/15 - 1792*Δ^(3:ℕ)*δ^(5:ℕ)*L^(8:ℕ)/3 - 7168*Δ^(3:ℕ)*δ^(5:ℕ)*L^(7:ℕ)/3 + 9280*Δ^(3:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/3 + 52928*Δ^(3:ℕ)*δ^(5:ℕ)*L^(5:ℕ)/3 + 41488*Δ^(3:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 - 13600*Δ^(3:ℕ)*δ^(5:ℕ)*L^(3:ℕ)/3 - 137456*Δ^(3:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/3 - 120640*Δ^(3:ℕ)*δ^(5:ℕ)*L/3 - 13248*Δ^(3:ℕ)*δ^(5:ℕ) - 608*Δ^(3:ℕ)*δ^(4:ℕ)*L^(8:ℕ)/3 - 2432*Δ^(3:ℕ)*δ^(4:ℕ)*L^(7:ℕ)/3 - 8*Δ^(3:ℕ)*δ^(4:ℕ)*L^(6:ℕ) + 8440*Δ^(3:ℕ)*δ^(4:ℕ)*L^(5:ℕ)/3 + 20712*Δ^(3:ℕ)*δ^(4:ℕ)*L^(4:ℕ) + 107368*Δ^(3:ℕ)*δ^(4:ℕ)*L^(3:ℕ)/3 - 126968*Δ^(3:ℕ)*δ^(4:ℕ)*L^(2:ℕ)/3 - 178840*Δ^(3:ℕ)*δ^(4:ℕ)*L/3 - 6848*Δ^(3:ℕ)*δ^(4:ℕ)/3 - 4784*Δ^(3:ℕ)*δ^(3:ℕ)*L^(8:ℕ)/3 - 19136*Δ^(3:ℕ)*δ^(3:ℕ)*L^(7:ℕ)/3 + 6560*Δ^(3:ℕ)*δ^(3:ℕ)*L^(6:ℕ) + 126016*Δ^(3:ℕ)*δ^(3:ℕ)*L^(5:ℕ)/3 + 95600*Δ^(3:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 - 41152*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 - 120800*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ)/3 - 25344*Δ^(3:ℕ)*δ^(3:ℕ)*L - 16064*Δ^(3:ℕ)*δ^(3:ℕ) - 35*Δ^(3:ℕ)*δ^(2:ℕ)*L^(8:ℕ) - 140*Δ^(3:ℕ)*δ^(2:ℕ)*L^(7:ℕ) - 46*Δ^(3:ℕ)*δ^(2:ℕ)*L^(6:ℕ) + 352*Δ^(3:ℕ)*δ^(2:ℕ)*L^(5:ℕ) + 7445*Δ^(3:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 + 12640*Δ^(3:ℕ)*δ^(2:ℕ)*L^(3:ℕ)/3 - 7934*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ)/3 - 14008*Δ^(3:ℕ)*δ^(2:ℕ)*L/3 - 2788*Δ^(3:ℕ)*δ^(2:ℕ)/5 - 516*Δ^(3:ℕ)*δ*L^(8:ℕ) - 2064*Δ^(3:ℕ)*δ*L^(7:ℕ) + 4372*Δ^(3:ℕ)*δ*L^(6:ℕ)/3 + 11596*Δ^(3:ℕ)*δ*L^(5:ℕ) + 27008*Δ^(3:ℕ)*δ*L^(4:ℕ)/3 - 11188*Δ^(3:ℕ)*δ*L^(3:ℕ)/3 - 22256*Δ^(3:ℕ)*δ*L^(2:ℕ)/3 - 9832*Δ^(3:ℕ)*δ*L/3 - 816*Δ^(3:ℕ)*δ + 64*Δ^(2:ℕ)*δ^(10:ℕ) - 256*Δ^(2:ℕ)*δ^(9:ℕ)*L^(2:ℕ)/3 - 256*Δ^(2:ℕ)*δ^(9:ℕ)*L/3 + 3968*Δ^(2:ℕ)*δ^(9:ℕ)/3 + 64*Δ^(2:ℕ)*δ^(8:ℕ)*L^(4:ℕ) + 128*Δ^(2:ℕ)*δ^(8:ℕ)*L^(3:ℕ) - 4544*Δ^(2:ℕ)*δ^(8:ℕ)*L^(2:ℕ)/3 - 4736*Δ^(2:ℕ)*δ^(8:ℕ)*L/3 + 7168*Δ^(2:ℕ)*δ^(8:ℕ) - 128*Δ^(2:ℕ)*δ^(7:ℕ)*L^(6:ℕ)/3 - 128*Δ^(2:ℕ)*δ^(7:ℕ)*L^(5:ℕ) + 2752*Δ^(2:ℕ)*δ^(7:ℕ)*L^(4:ℕ)/3 + 2048*Δ^(2:ℕ)*δ^(7:ℕ)*L^(3:ℕ) - 6848*Δ^(2:ℕ)*δ^(7:ℕ)*L^(2:ℕ) - 23680*Δ^(2:ℕ)*δ^(7:ℕ)*L/3 + 19712*Δ^(2:ℕ)*δ^(7:ℕ)/3 + 256*Δ^(2:ℕ)*δ^(6:ℕ)*L^(8:ℕ)/3 + 1024*Δ^(2:ℕ)*δ^(6:ℕ)*L^(7:ℕ)/3 - 4736*Δ^(2:ℕ)*δ^(6:ℕ)*L^(6:ℕ)/3 - 17792*Δ^(2:ℕ)*δ^(6:ℕ)*L^(5:ℕ)/3 + 7344*Δ^(2:ℕ)*δ^(6:ℕ)*L^(4:ℕ) + 74912*Δ^(2:ℕ)*δ^(6:ℕ)*L^(3:ℕ)/3 - 26416*Δ^(2:ℕ)*δ^(6:ℕ)*L^(2:ℕ)/3 - 22336*Δ^(2:ℕ)*δ^(6:ℕ)*L - 17296*Δ^(2:ℕ)*δ^(6:ℕ) + 512*Δ^(2:ℕ)*δ^(5:ℕ)*L^(10:ℕ)/15 + 512*Δ^(2:ℕ)*δ^(5:ℕ)*L^(9:ℕ)/3 - 256*Δ^(2:ℕ)*δ^(5:ℕ)*L^(8:ℕ) - 2048*Δ^(2:ℕ)*δ^(5:ℕ)*L^(7:ℕ) - 38864*Δ^(2:ℕ)*δ^(5:ℕ)*L^(6:ℕ)/15 + 112*Δ^(2:ℕ)*δ^(5:ℕ)*L^(5:ℕ) + 51440*Δ^(2:ℕ)*δ^(5:ℕ)*L^(4:ℕ)/3 + 31376*Δ^(2:ℕ)*δ^(5:ℕ)*L^(3:ℕ) - 161888*Δ^(2:ℕ)*δ^(5:ℕ)*L^(2:ℕ)/15 - 78208*Δ^(2:ℕ)*δ^(5:ℕ)*L/3 - 102272*Δ^(2:ℕ)*δ^(5:ℕ)/15 + 464*Δ^(2:ℕ)*δ^(4:ℕ)*L^(8:ℕ)/3 + 1856*Δ^(2:ℕ)*δ^(4:ℕ)*L^(7:ℕ)/3 - 8968*Δ^(2:ℕ)*δ^(4:ℕ)*L^(6:ℕ)/3 - 33400*Δ^(2:ℕ)*δ^(4:ℕ)*L^(5:ℕ)/3 + 28480*Δ^(2:ℕ)*δ^(4:ℕ)*L^(4:ℕ)/3 + 38264*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 18584*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 7520*Δ^(2:ℕ)*δ^(4:ℕ)*L/3 - 10528*Δ^(2:ℕ)*δ^(4:ℕ) + 320*Δ^(2:ℕ)*δ^(3:ℕ)*L^(10:ℕ)/3 + 1600*Δ^(2:ℕ)*δ^(3:ℕ)*L^(9:ℕ)/3 - 2240*Δ^(2:ℕ)*δ^(3:ℕ)*L^(8:ℕ)/3 - 18560*Δ^(2:ℕ)*δ^(3:ℕ)*L^(7:ℕ)/3 - 18176*Δ^(2:ℕ)*δ^(3:ℕ)*L^(6:ℕ)/3 + 17152*Δ^(2:ℕ)*δ^(3:ℕ)*L^(5:ℕ)/3 + 73472*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ)/3 + 31168*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 8064*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 5376*Δ^(2:ℕ)*δ^(3:ℕ)*L - 3840*Δ^(2:ℕ)*δ^(3:ℕ) + 14*Δ^(2:ℕ)*δ^(2:ℕ)*L^(8:ℕ) + 56*Δ^(2:ℕ)*δ^(2:ℕ)*L^(7:ℕ) - 416*Δ^(2:ℕ)*δ^(2:ℕ)*L^(6:ℕ) - 1444*Δ^(2:ℕ)*δ^(2:ℕ)*L^(5:ℕ) + 2186*Δ^(2:ℕ)*δ^(2:ℕ)*L^(4:ℕ)/3 + 11788*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ)/3 + 3180*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 2896*Δ^(2:ℕ)*δ^(2:ℕ)*L/3 - 408*Δ^(2:ℕ)*δ^(2:ℕ) + 206*Δ^(2:ℕ)*δ*L^(10:ℕ)/5 + 206*Δ^(2:ℕ)*δ*L^(9:ℕ) - 586*Δ^(2:ℕ)*δ*L^(8:ℕ)/3 - 6052*Δ^(2:ℕ)*δ*L^(7:ℕ)/3 - 31826*Δ^(2:ℕ)*δ*L^(6:ℕ)/15 + 4682*Δ^(2:ℕ)*δ*L^(5:ℕ)/3 + 16714*Δ^(2:ℕ)*δ*L^(4:ℕ)/3 + 5776*Δ^(2:ℕ)*δ*L^(3:ℕ) + 84088*Δ^(2:ℕ)*δ*L^(2:ℕ)/15 + 3376*Δ^(2:ℕ)*δ*L - 576*Δ^(2:ℕ)*δ/5 + 192*Δ*δ^(10:ℕ)/5 - 128*Δ*δ^(9:ℕ)*L^(2:ℕ)/3 - 128*Δ*δ^(9:ℕ)*L/3 + 512*Δ*δ^(9:ℕ) + 64*Δ*δ^(8:ℕ)*L^(4:ℕ)/3 + 128*Δ*δ^(8:ℕ)*L^(3:ℕ)/3 - 1472*Δ*δ^(8:ℕ)*L^(2:ℕ)/3 - 512*Δ*δ^(8:ℕ)*L + 1536*Δ*δ^(8:ℕ) + 128*Δ*δ^(7:ℕ)*L^(4:ℕ) + 256*Δ*δ^(7:ℕ)*L^(3:ℕ) - 3968*Δ*δ^(7:ℕ)*L^(2:ℕ)/3 - 4352*Δ*δ^(7:ℕ)*L/3 - 1024*Δ*δ^(7:ℕ) + 64*Δ*δ^(6:ℕ)*L^(8:ℕ)/3 + 256*Δ*δ^(6:ℕ)*L^(7:ℕ)/3 - 64*Δ*δ^(6:ℕ)*L^(6:ℕ)/3 - 1088*Δ*δ^(6:ℕ)*L^(5:ℕ)/3 - 3368*Δ*δ^(6:ℕ)*L^(4:ℕ)/3 - 4624*Δ*δ^(6:ℕ)*L^(3:ℕ)/3 + 3448*Δ*δ^(6:ℕ)*L^(2:ℕ) + 4144*Δ*δ^(6:ℕ)*L - 30144*Δ*δ^(6:ℕ)/5 + 512*Δ*δ^(5:ℕ)*L^(8:ℕ)/3 + 2048*Δ*δ^(5:ℕ)*L^(7:ℕ)/3 - 4480*Δ*δ^(5:ℕ)*L^(6:ℕ)/3 - 20608*Δ*δ^(5:ℕ)*L^(5:ℕ)/3 + 6848*Δ*δ^(5:ℕ)*L^(4:ℕ)/3 + 50432*Δ*δ^(5:ℕ)*L^(3:ℕ)/3 + 12736*Δ*δ^(5:ℕ)*L^(2:ℕ)/3 - 16256*Δ*δ^(5:ℕ)*L/3 + 512*Δ*δ^(5:ℕ) + 224*Δ*δ^(4:ℕ)*L^(8:ℕ)/3 + 896*Δ*δ^(4:ℕ)*L^(7:ℕ)/3 - 1640*Δ*δ^(4:ℕ)*L^(6:ℕ)/3 - 8056*Δ*δ^(4:ℕ)*L^(5:ℕ)/3 - 2632*Δ*δ^(4:ℕ)*L^(4:ℕ) - 440*Δ*δ^(4:ℕ)*L^(3:ℕ) + 43168*Δ*δ^(4:ℕ)*L^(2:ℕ)/3 + 14112*Δ*δ^(4:ℕ)*L - 2688*Δ*δ^(4:ℕ) - 32*Δ*δ^(3:ℕ)*L^(10:ℕ)/3 - 160*Δ*δ^(3:ℕ)*L^(9:ℕ)/3 + 1904*Δ*δ^(3:ℕ)*L^(8:ℕ)/3 + 8576*Δ*δ^(3:ℕ)*L^(7:ℕ)/3 - 9472*Δ*δ^(3:ℕ)*L^(6:ℕ)/3 - 59104*Δ*δ^(3:ℕ)*L^(5:ℕ)/3 - 18704*Δ*δ^(3:ℕ)*L^(4:ℕ)/3 + 23808*Δ*δ^(3:ℕ)*L^(3:ℕ) + 16448*Δ*δ^(3:ℕ)*L^(2:ℕ) + 768*Δ*δ^(3:ℕ)*L + 23*Δ*δ^(2:ℕ)*L^(8:ℕ) + 92*Δ*δ^(2:ℕ)*L^(7:ℕ) - 70*Δ*δ^(2:ℕ)*L^(6:ℕ) - 532*Δ*δ^(2:ℕ)*L^(5:ℕ) - 1127*Δ*δ^(2:ℕ)*L^(4:ℕ)/3 + 728*Δ*δ^(2:ℕ)*L^(3:ℕ)/3 + 5044*Δ*δ^(2:ℕ)*L^(2:ℕ)/3 + 1456*Δ*δ^(2:ℕ)*L - 288*Δ*δ^(2:ℕ)/5 - 34*Δ*δ*L^(10:ℕ)/3 - 170*Δ*δ*L^(9:ℕ)/3 + 752*Δ*δ*L^(8:ℕ)/3 + 4028*Δ*δ*L^(7:ℕ)/3 - 1834*Δ*δ*L^(6:ℕ)/3 - 20314*Δ*δ*L^(5:ℕ)/3 - 3132*Δ*δ*L^(4:ℕ) + 20104*Δ*δ*L^(3:ℕ)/3 + 6256*Δ*δ*L^(2:ℕ) + 1536*Δ*δ*L - 64*δ^(6:ℕ)*L^(8:ℕ)/3 - 256*δ^(6:ℕ)*L^(7:ℕ)/3 + 896*δ^(6:ℕ)*L^(6:ℕ)/3 + 3584*δ^(6:ℕ)*L^(5:ℕ)/3 - 3136*δ^(6:ℕ)*L^(4:ℕ)/3 - 12544*δ^(6:ℕ)*L^(3:ℕ)/3 + 768*δ^(6:ℕ)*L^(2:ℕ) + 3072*δ^(6:ℕ)*L - 128*δ^(5:ℕ)*L^(10:ℕ)/15 - 128*δ^(5:ℕ)*L^(9:ℕ)/3 + 256*δ^(5:ℕ)*L^(8:ℕ)/3 + 1792*δ^(5:ℕ)*L^(7:ℕ)/3 + 896*δ^(5:ℕ)*L^(6:ℕ)/15 - 6272*δ^(5:ℕ)*L^(5:ℕ)/3 - 4096*δ^(5:ℕ)*L^(4:ℕ)/3 + 1536*δ^(5:ℕ)*L^(3:ℕ) + 6144*δ^(5:ℕ)*L^(2:ℕ)/5 - 80*δ^(4:ℕ)*L^(8:ℕ)/3 - 320*δ^(4:ℕ)*L^(7:ℕ)/3 + 1120*δ^(4:ℕ)*L^(6:ℕ)/3 + 4480*δ^(4:ℕ)*L^(5:ℕ)/3 - 3920*δ^(4:ℕ)*L^(4:ℕ)/3 - 15680*δ^(4:ℕ)*L^(3:ℕ)/3 + 960*δ^(4:ℕ)*L^(2:ℕ) + 3840*δ^(4:ℕ)*L - 32*δ^(3:ℕ)*L^(10:ℕ) - 160*δ^(3:ℕ)*L^(9:ℕ) + 320*δ^(3:ℕ)*L^(8:ℕ) + 2240*δ^(3:ℕ)*L^(7:ℕ) + 224*δ^(3:ℕ)*L^(6:ℕ) - 7840*δ^(3:ℕ)*L^(5:ℕ) - 5120*δ^(3:ℕ)*L^(4:ℕ) + 5760*δ^(3:ℕ)*L^(3:ℕ) + 4608*δ^(3:ℕ)*L^(2:ℕ) - 2*δ^(2:ℕ)*L^(8:ℕ) - 8*δ^(2:ℕ)*L^(7:ℕ) + 28*δ^(2:ℕ)*L^(6:ℕ) + 112*δ^(2:ℕ)*L^(5:ℕ) - 98*δ^(2:ℕ)*L^(4:ℕ) - 392*δ^(2:ℕ)*L^(3:ℕ) + 72*δ^(2:ℕ)*L^(2:ℕ) + 288*δ^(2:ℕ)*L - 172*δ*L^(10:ℕ)/15 - 172*δ*L^(9:ℕ)/3 + 344*δ*L^(8:ℕ)/3 + 2408*δ*L^(7:ℕ)/3 + 1204*δ*L^(6:ℕ)/15 - 8428*δ*L^(5:ℕ)/3 - 5504*δ*L^(4:ℕ)/3 + 2064*δ*L^(3:ℕ) + 8256*δ*L^(2:ℕ)/5

/-- Denominator of the closed level-`5` ratio. -/
def mcRclD5 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (2*Δ + 1) * (-Δ + L - 3) * (-Δ + L - 2) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2) * (Δ + L + 3) * (Δ + L + 4)

/-- Closed form of the level-`5` ratio `levelSum 5 / levelSum 0`. -/
def mcRcl5 (Δ L δ : ℝ) : ℝ := mcRclN5 Δ L δ / mcRclD5 Δ L

theorem mcRcl5_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcRcl5 Δ L δ * mcRclD5 Δ L = mcRclN5 Δ L δ := by
  have h : mcRclD5 Δ L ≠ 0 := by
    unfold mcRclD5
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcRcl5, div_mul_cancel₀ _ h]

/-! ## The closed ratios reproduce `rpB1` … `rpB5` -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem mcRatioCl_one (Δ δ : ℝ) (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) :
    rpPref δ 1 + mcRcl1 Δ ℓ δ = rpB1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hD : ((2 * (ℓ : ℝ) + 1) * (Δ + ℓ) * (Δ - ℓ - 1)) ≠ 0 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have : (0:ℝ) < ((2 * (ℓ : ℝ) + 1) * (Δ + ℓ) * (Δ - ℓ - 1)) := by
      apply_rules [mul_pos] <;> linarith
    exact this.ne'
  have hm := rpB1_mul hΔ δ
  apply mul_right_cancel₀ hD
  rw [hm]
  have h1 := mcRcl1_mul Δ ℓ δ hL hΔ
  simp only [rpPref_one, mcRclD1, mcRclN1] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((-Δ + L + 1) * (Δ + L)) ≠ 0 := (mul_ne_zero (ne_of_lt (by linarith)) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination (-(Δ + L)*(2*L + 1)*(-Δ + L + 1)) * h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem mcRatioCl_two (Δ δ : ℝ) (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) :
    rpPref δ 2 + rpPref δ 1 * mcRcl1 Δ ℓ δ + mcRcl2 Δ ℓ δ = rpB2 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hD : ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) ≠ 0 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have : (0:ℝ) < ((Δ - ℓ - 1) * (Δ - ℓ) * (Δ + ℓ) * (Δ + ℓ + 1) * (2 * Δ - 1)) := by
      apply_rules [mul_pos] <;> linarith
    exact this.ne'
  have hm := rpB2_mul hΔ δ
  apply mul_right_cancel₀ hD
  rw [hm]
  have h1 := mcRcl1_mul Δ ℓ δ hL hΔ
  have h2 := mcRcl2_mul Δ ℓ δ hL hΔ
  simp only [rpPref_two, rpPref_one, mcRclD1, mcRclN1, mcRclD2, mcRclN2] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*Δ - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination (-4*δ*(-Δ + L)^(2:ℕ)*(Δ + L)*(2*Δ - 1)^(2:ℕ)*(-Δ + L + 1)*(Δ + L + 1)^(2:ℕ)) * h1 + ((-Δ + L)*(Δ + L)*(2*Δ - 1)*(-Δ + L + 1)*(Δ + L + 1)) * h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem mcRatioCl_three (Δ δ : ℝ) (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) :
    rpPref δ 3 + rpPref δ 2 * mcRcl1 Δ ℓ δ + rpPref δ 1 * mcRcl2 Δ ℓ δ + mcRcl3 Δ ℓ δ = rpB3 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hD : (3 * rpD6 Δ ℓ) ≠ 0 := by
    have := rpD6_pos hΔ
    positivity
  have hm := rpB3_mul hΔ δ
  apply mul_right_cancel₀ hD
  rw [hm]
  have h1 := mcRcl1_mul Δ ℓ δ hL hΔ
  have h2 := mcRcl2_mul Δ ℓ δ hL hΔ
  have h3 := mcRcl3_mul Δ ℓ δ hL hΔ
  simp only [rpPref_three, rpPref_one, rpPref_two, mcRclD1, mcRclN1, mcRclD2, mcRclN2, mcRclD3, mcRclN3, rpB3Num, rpP5, rpD6] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*Δ - 1) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination (-24*δ^(2:ℕ)*(-Δ + L)^(2:ℕ)*(Δ + L)*(2*Δ - 1)^(2:ℕ)*(-Δ + L - 1)^(2:ℕ)*(-Δ + L + 1)*(Δ + L + 1)^(2:ℕ)*(Δ + L + 2)^(2:ℕ)) * h1 + (12*δ*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(-Δ + L - 1)^(2:ℕ)*(-Δ + L + 1)*(Δ + L + 1)*(Δ + L + 2)^(2:ℕ)) * h2 + (-3*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(-Δ + L - 1)*(-Δ + L + 1)*(Δ + L + 1)*(Δ + L + 2)) * h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem mcRatioCl_four (Δ δ : ℝ) (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) :
    rpPref δ 4 + rpPref δ 3 * mcRcl1 Δ ℓ δ + rpPref δ 2 * mcRcl2 Δ ℓ δ + rpPref δ 1 * mcRcl3 Δ ℓ δ + mcRcl4 Δ ℓ δ = rpB4 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hD : (6 * rpD8 Δ ℓ) ≠ 0 := by
    have := rpD8_pos hΔ
    positivity
  have hm := rpB4_mul hΔ δ
  apply mul_right_cancel₀ hD
  rw [hm]
  have h1 := mcRcl1_mul Δ ℓ δ hL hΔ
  have h2 := mcRcl2_mul Δ ℓ δ hL hΔ
  have h3 := mcRcl3_mul Δ ℓ δ hL hΔ
  have h4 := mcRcl4_mul Δ ℓ δ hL hΔ
  simp only [rpPref_four, rpPref_one, rpPref_two, rpPref_three, mcRclD1, mcRclN1, mcRclD2, mcRclN2, mcRclD3, mcRclN3, mcRclD4, mcRclN4, rpN4, rpD8] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*Δ - 1) * (2*Δ + 1) * (-Δ + L - 2) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2) * (Δ + L + 3)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination (-8*δ*(-Δ + L)^(2:ℕ)*(Δ + L)*(2*Δ - 1)^(2:ℕ)*(2*Δ + 1)^(2:ℕ)*(8*δ^(2:ℕ) + 1)*(-Δ + L - 2)^(2:ℕ)*(-Δ + L - 1)^(2:ℕ)*(-Δ + L + 1)*(Δ + L + 1)^(2:ℕ)*(Δ + L + 2)^(2:ℕ)*(Δ + L + 3)^(2:ℕ)) * h1 + (48*δ^(2:ℕ)*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(2*Δ + 1)^(2:ℕ)*(-Δ + L - 2)^(2:ℕ)*(-Δ + L - 1)^(2:ℕ)*(-Δ + L + 1)*(Δ + L + 1)*(Δ + L + 2)^(2:ℕ)*(Δ + L + 3)^(2:ℕ)) * h2 + (-24*δ*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(2*Δ + 1)^(2:ℕ)*(-Δ + L - 2)^(2:ℕ)*(-Δ + L - 1)*(-Δ + L + 1)*(Δ + L + 1)*(Δ + L + 2)*(Δ + L + 3)^(2:ℕ)) * h3 + (6*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(2*Δ + 1)*(-Δ + L - 2)*(-Δ + L - 1)*(-Δ + L + 1)*(Δ + L + 1)*(Δ + L + 2)*(Δ + L + 3)) * h4

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
