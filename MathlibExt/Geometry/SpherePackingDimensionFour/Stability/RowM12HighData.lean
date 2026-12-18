/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Bridge/RowM12HighData.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Data for the row `m = 12`, `Σ ≥ 3/10` of the table of Appendix D

The multipliers `z_k`, `w_E`, `w_lo`, `w_hi` and the lower bounds `μ_𝖠`, `μ_𝖡` of the certificate
of item (a) of Section D.5 on `[3/10, 39/25]`, and the proofs, by nonnegative Bernstein
coefficients on subintervals, that `r_𝖠 ≥ μ_𝖠` on `[−1, −c_*]` and `r_𝖡 ≥ μ_𝖡` on `[−c_*, a]`,
used in `caseTop`.
-/

namespace D4Packing.Bridge

/-- The multipliers `z_1, …, z_17` of the certificate for `Σ ≥ 3/10` (zero unless listed). -/
noncomputable def topZ : ℕ → ℝ
  | 1 => (19725197 / 200000000 : ℝ)
  | 2 => (67900903 / 200000000 : ℝ)
  | 3 => (1578837 / 8000000 : ℝ)
  | 4 => (141501897 / 500000000 : ℝ)
  | 5 => (23330647 / 200000000 : ℝ)
  | 10 => (182854773 / 500000000 : ℝ)
  | 11 => (18920011 / 500000000 : ℝ)
  | 17 => (23148729 / 1000000000 : ℝ)
  | _ => 0

/-- `w_E` of the certificate for `Σ ≥ 3/10`. -/
noncomputable def topWE : ℝ := (0 : ℝ)

/-- `w_lo` of the certificate for `Σ ≥ 3/10`. -/
noncomputable def topWlo : ℝ := (4649287499 / 1000000000 : ℝ)

/-- `w_hi` of the certificate for `Σ ≥ 3/10`. -/
noncomputable def topWhi : ℝ := (0 : ℝ)

/-- The lower bound `μ_𝖠` for `r_𝖠` on `[−1, −c_*]` of the certificate for `Σ ≥ 3/10`. -/
noncomputable def topMuA : ℝ := (-514595259193 / 1000000000000 : ℝ)

/-- The lower bound `μ_𝖡` for `r_𝖡` on `[−c_*, a]` of the certificate for `Σ ≥ 3/10`. -/
noncomputable def topMuB : ℝ := (17961598287 / 200000000000 : ℝ)

noncomputable section

/-- `r_𝖠 − μ_𝖠`, in powers of `t`. -/
def topPA (t : ℝ) : ℝ :=
  (-133480990651031 / 33000000000000 : ℝ) * t ^ 0 + (-4652520801 / 1000000000 :
      ℝ) * t ^ 1 + (1550619444637 / 1113750000000 : ℝ) * t ^ 2 + (55890761597 / 8100000000 : ℝ) * t
      ^ 3 + (-76763972869 / 17402343750 : ℝ) * t ^ 4 + (-65358999179 / 1012500000 :
      ℝ) * t ^ 5 + (-59678656291 / 1740234375 : ℝ) * t ^ 6 + (13730694481 / 63281250 : ℝ) * t ^ 7 +
      (221301129517 / 1740234375 : ℝ) * t ^ 8 + (-1065582727 / 2343750 : ℝ) * t ^ 9 + (-731419092 /
      21484375 : ℝ) * t ^ 10 + (5579584882 / 5859375 : ℝ) * t ^ 11 + (0 : ℝ) * t ^ 12 + (-432109608
      / 390625 : ℝ) * t ^ 13 + (0 : ℝ) * t ^ 14 + (1316905472 / 1953125 : ℝ) * t ^ 15 + (0 : ℝ) * t
      ^ 16 + (-329226368 / 1953125 : ℝ) * t ^ 17

theorem topPA_leaf0 (t : ℝ) (h1 : (-1 : ℝ) ≤ t) (h2 : t ≤ (-87 / 100 : ℝ)) : 0 ≤ topPA t := by
  have ha : 0 ≤ t - (-1 : ℝ) := by linarith
  have hb : 0 ≤ (-87 / 100 : ℝ) - t := by linarith
  have e : topPA t * (8650415919381337933 / 10000000000000000000000000000000000 : ℝ) = (193 /
      1000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 0 * ((-87 / 100 :
      ℝ) - t) ^ 17 + (2498364323873 / 3000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 1 * ((-87 / 100 : ℝ) -
      t) ^ 16 + (2855943149724487 / 225000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 2 * ((-87 / 100 :
      ℝ) - t) ^ 15 + (6008756753992693487 / 67500000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 3 * ((-87 /
      100 : ℝ) - t) ^ 14 + (241956563641074934499 / 632812500000000000 : ℝ) * (t - (-1 : ℝ)) ^ 4 *
      ((-87 / 100 : ℝ) - t) ^ 13 + (627917723005856695409933 / 556875000000000000000 : ℝ) * (t - (-1
      : ℝ)) ^ 5 * ((-87 / 100 : ℝ) - t) ^ 12 + (421627424094708360415003 / 174023437500000000000 :
      ℝ) * (t - (-1 : ℝ)) ^ 6 * ((-87 / 100 :
      ℝ) - t) ^ 11 + (91047616525881475343062361 / 23203125000000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 7
      * ((-87 / 100 : ℝ) - t) ^ 10 + (56651478358764113265485088083 / 11601562500000000000000000 :
      ℝ) * (t - (-1 : ℝ)) ^ 8 * ((-87 / 100 :
      ℝ) - t) ^ 9 + (1093270560654943913824907710879 / 232031250000000000000000000 : ℝ) * (t - (-1 :
      ℝ)) ^ 9 * ((-87 / 100 : ℝ) - t) ^ 8 + (102317230687400693381093249347073 /
      29003906250000000000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 10 * ((-87 / 100 :
      ℝ) - t) ^ 7 + (5899031748026916250765617652337627 / 2900390625000000000000000000000 : ℝ) * (t
      - (-1 : ℝ)) ^ 11 * ((-87 / 100 :
      ℝ) - t) ^ 6 + (21443477354431712018042171024487017 / 24169921875000000000000000000000 : ℝ) *
      (t - (-1 : ℝ)) ^ 12 * ((-87 / 100 : ℝ) - t) ^ 5 + (112146966247361570675607323137257431 /
      395507812500000000000000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 13 * ((-87 / 100 :
      ℝ) - t) ^ 4 + (155004226873631095136282641187690021 / 2471923828125000000000000000000000 : ℝ)
      * (t - (-1 : ℝ)) ^ 14 * ((-87 / 100 : ℝ) - t) ^ 3 + (5303628147300987269459353116257981693 /
      617980957031250000000000000000000000 : ℝ) * (t - (-1 : ℝ)) ^ 15 * ((-87 / 100 :
      ℝ) - t) ^ 2 + (22582526384078203049085636657983518939 / 41198730468750000000000000000000000000
      : ℝ) * (t - (-1 : ℝ)) ^ 16 * ((-87 / 100 :
      ℝ) - t) ^ 1 + (1212287168867928746176904143 / 1373291015625000000000000000000000000000 : ℝ) *
      (t - (-1 : ℝ)) ^ 17 * ((-87 / 100 : ℝ) - t) ^ 0 := by
    unfold topPA; ring
  have hpos : 0 ≤ topPA t * (8650415919381337933 / 10000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPA_nonneg (t : ℝ) (h1 : (-1 : ℝ) ≤ t) (h2 : t ≤ (-87 / 100 : ℝ)) : 0 ≤ topPA t := by
  exact topPA_leaf0 t h1 h2

/-- `𝓗 − Σ_k z_k Z_k − (w_E/4)(t + ½)² − μ_𝖡`, in powers of `t`. -/
def topPB1 (t : ℝ) : ℝ :=
  (37909049 / 6600000000000 : ℝ) * t ^ 0 + (-1616651 / 500000000 : ℝ) * t ^ 1 + (1550619444637 /
      1113750000000 : ℝ) * t ^ 2 + (55890761597 / 8100000000 : ℝ) * t ^ 3 + (-76763972869 /
      17402343750 : ℝ) * t ^ 4 + (-65358999179 / 1012500000 : ℝ) * t ^ 5 + (-59678656291 /
      1740234375 : ℝ) * t ^ 6 + (13730694481 / 63281250 : ℝ) * t ^ 7 + (221301129517 / 1740234375 :
      ℝ) * t ^ 8 + (-1065582727 / 2343750 : ℝ) * t ^ 9 + (-731419092 / 21484375 : ℝ) * t ^ 10 +
      (5579584882 / 5859375 : ℝ) * t ^ 11 + (0 : ℝ) * t ^ 12 + (-432109608 / 390625 :
      ℝ) * t ^ 13 + (0 : ℝ) * t ^ 14 + (1316905472 / 1953125 : ℝ) * t ^ 15 + (0 : ℝ) * t ^ 16 +
      (-329226368 / 1953125 : ℝ) * t ^ 17

theorem topPB1_leaf0 (t : ℝ) (h1 : (-87 / 100 : ℝ) ≤ t) (h2 : t ≤ (-143 / 200 :
    ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-87 / 100 : ℝ) := by linarith
  have hb : 0 ≤ (-143 / 200 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 1310720000000000000000000000000000000000 :
      ℝ) = (5663785697150450117928746176904143 / 1373291015625000000000000000000000000000 : ℝ) * (t
      - (-87 / 100 : ℝ)) ^ 0 * ((-143 / 200 :
      ℝ) - t) ^ 17 + (553400741226893959741526555799027048677 /
      8239746093750000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 1 * ((-143 / 200 :
      ℝ) - t) ^ 16 + (4985756332487765264346122206828253000459 /
      6179809570312500000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 2 * ((-143 / 200 :
      ℝ) - t) ^ 15 + (11048698550516402182856898700615424207651 /
      2471923828125000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 3 * ((-143 / 200 :
      ℝ) - t) ^ 14 + (149758042737642123595867488480178346107973 /
      9887695312500000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 4 * ((-143 / 200 :
      ℝ) - t) ^ 13 + (12723647164037003431821226346242001560415057 /
      362548828125000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 5 * ((-143 / 200 :
      ℝ) - t) ^ 12 + (21342960753966716775065323807484679213153973 /
      362548828125000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 6 * ((-143 / 200 :
      ℝ) - t) ^ 11 + (53503932158343887716260970374015423774447881 /
      725097656250000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 7 * ((-143 / 200 :
      ℝ) - t) ^ 10 + (81550753461898500102273940765070449419437609 /
      1160156250000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 8 * ((-143 / 200 :
      ℝ) - t) ^ 9 + (118868649781751418335069943513893359031754001 /
      2320312500000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 9 * ((-143 / 200 :
      ℝ) - t) ^ 8 + (15030325910958349848676782725201434262040799 /
      527343750000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 10 * ((-143 / 200 :
      ℝ) - t) ^ 7 + (416650731374665390408543564182135462011364131 /
      34804687500000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 11 * ((-143 / 200
      : ℝ) - t) ^ 6 + (516899964188019514653415608620062559479243859 /
      139218750000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 12 * ((-143 / 200
      : ℝ) - t) ^ 5 + (45605638335141566883442828369605937872992327 /
      55687500000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 13 * ((-143 / 200
      : ℝ) - t) ^ 4 + (203640181712288539186512857688019944087013 /
      1687500000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 14 * ((-143 / 200 :
      ℝ) - t) ^ 3 + (661007575651939137734647945679374151743109 /
      61875000000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 15 * ((-143 / 200
      : ℝ) - t) ^ 2 + (157679505387495497482603367538644395346167 /
      330000000000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 16 * ((-143 / 200
      : ℝ) - t) ^ 1 + (2209615923012126674178267314877865806613 /
      220000000000000000000000000000000000000000000 : ℝ) * (t - (-87 / 100 : ℝ)) ^ 17 * ((-143 / 200
      : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 / 1310720000000000000000000000000000000000
      : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_leaf1 (t : ℝ) (h1 : (-143 / 200 : ℝ) ≤ t) (h2 : t ≤ (-51 / 80 :
    ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-143 / 200 : ℝ) := by linarith
  have hb : 0 ≤ (-51 / 80 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 171798691840000000000000000000000000000000000 :
      ℝ) = (2209615923012126674178267314877865806613 / 220000000000000000000000000000000000000000000
      : ℝ) * (t - (-143 / 200 : ℝ)) ^ 0 * ((-51 / 80 :
      ℝ) - t) ^ 17 + (4542445089172877236813632819804935543891 /
      264000000000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 1 * ((-51 / 80 :
      ℝ) - t) ^ 16 + (37124489620425716030344159684071237151 /
      3600000000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 2 * ((-51 / 80 :
      ℝ) - t) ^ 15 + (33760101562356076187799014930614944893731 /
      9504000000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 3 * ((-51 / 80 :
      ℝ) - t) ^ 14 + (794921637884881651524824481165115226412707 /
      22809600000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 4 * ((-51 / 80 :
      ℝ) - t) ^ 13 + (7549907282614573950145594945890498531157387 /
      45619200000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 5 * ((-51 / 80 :
      ℝ) - t) ^ 12 + (4536950208910481776591656288923859333584159 /
      9123840000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 6 * ((-51 / 80 :
      ℝ) - t) ^ 11 + (38596451108022763394690372350180782946301 /
      36864000000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 7 * ((-51 / 80 :
      ℝ) - t) ^ 10 + (632481195493621573857213914770650093851881 /
      389283840000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 8 * ((-51 / 80 :
      ℝ) - t) ^ 9 + (297199915662984861690847272814622778818917 /
      155713536000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 9 * ((-51 / 80 :
      ℝ) - t) ^ 8 + (133862218652455861963896010002988184746769 /
      77856768000000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 10 * ((-51 / 80 :
      ℝ) - t) ^ 7 + (37089042867364795948489649128997652885521 /
      31142707200000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 11 * ((-51 / 80 :
      ℝ) - t) ^ 6 + (15700980665167822485254509513706258406797 /
      24914165760000000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 12 * ((-51 / 80 :
      ℝ) - t) ^ 5 + (1497594350197388140299779048276669741399 /
      5979399782400000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 13 * ((-51 / 80 :
      ℝ) - t) ^ 4 + (86602365108152459997910650057634367149 /
      1195879956480000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 14 * ((-51 / 80 :
      ℝ) - t) ^ 3 + (34412609861816949958924165761553547993 /
      2391759912960000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 15 * ((-51 / 80 :
      ℝ) - t) ^ 2 + (4482477852623868739487216883935160167 /
      2551210573824000000000000000000000000000 : ℝ) * (t - (-143 / 200 : ℝ)) ^ 16 * ((-51 / 80 :
      ℝ) - t) ^ 1 + (33823358869892109990466445084025769 / 340161409843200000000000000000000000000 :
      ℝ) * (t - (-143 / 200 : ℝ)) ^ 17 * ((-51 / 80 : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 /
      171798691840000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_leaf2 (t : ℝ) (h1 : (-51 / 80 : ℝ) ≤ t) (h2 : t ≤ (-14 / 25 :
    ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-51 / 80 : ℝ) := by linarith
  have hb : 0 ≤ (-14 / 25 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 171798691840000000000000000000000000000000000 :
      ℝ) = (33823358869892109990466445084025769 / 340161409843200000000000000000000000000 : ℝ) * (t
      - (-51 / 80 : ℝ)) ^ 0 * ((-14 / 25 :
      ℝ) - t) ^ 17 + (258904916199913706755107913280713183 / 159450660864000000000000000000000000000
      : ℝ) * (t - (-51 / 80 : ℝ)) ^ 1 * ((-14 / 25 :
      ℝ) - t) ^ 16 + (916019436263694015245056615309290919 / 74742497280000000000000000000000000000
      : ℝ) * (t - (-51 / 80 : ℝ)) ^ 2 * ((-14 / 25 :
      ℝ) - t) ^ 15 + (265238298302413775660151561375979091 / 4671406080000000000000000000000000000 :
      ℝ) * (t - (-51 / 80 : ℝ)) ^ 3 * ((-14 / 25 :
      ℝ) - t) ^ 14 + (208525652188898641534599052206722821 / 1153433600000000000000000000000000000 :
      ℝ) * (t - (-51 / 80 : ℝ)) ^ 4 * ((-14 / 25 :
      ℝ) - t) ^ 13 + (2784541388479339112059686495466379431 / 6635520000000000000000000000000000000
      : ℝ) * (t - (-51 / 80 : ℝ)) ^ 5 * ((-14 / 25 :
      ℝ) - t) ^ 12 + (134089000463457690719834911057742494309 /
      182476800000000000000000000000000000000 : ℝ) * (t - (-51 / 80 : ℝ)) ^ 6 * ((-14 / 25 :
      ℝ) - t) ^ 11 + (4707474060721398049834818017798967929 / 4752000000000000000000000000000000000
      : ℝ) * (t - (-51 / 80 : ℝ)) ^ 7 * ((-14 / 25 :
      ℝ) - t) ^ 10 + (1646982878143231576611059641334974933 / 1584000000000000000000000000000000000
      : ℝ) * (t - (-51 / 80 : ℝ)) ^ 8 * ((-14 / 25 :
      ℝ) - t) ^ 9 + (105616464394436173869551506667355953 / 123750000000000000000000000000000000 :
      ℝ) * (t - (-51 / 80 : ℝ)) ^ 9 * ((-14 / 25 :
      ℝ) - t) ^ 8 + (1269611412604635565168677031217689441 / 2320312500000000000000000000000000000 :
      ℝ) * (t - (-51 / 80 : ℝ)) ^ 10 * ((-14 / 25 :
      ℝ) - t) ^ 7 + (18503159276870260468134776598532327 / 67977905273437500000000000000000000 : ℝ)
      * (t - (-51 / 80 : ℝ)) ^ 11 * ((-14 / 25 : ℝ) -
      t) ^ 6 + (1128977525161663566807227294197525943 / 10876464843750000000000000000000000000 : ℝ)
      * (t - (-51 / 80 : ℝ)) ^ 12 * ((-14 / 25 : ℝ) - t) ^ 5 + (11367594208607940590574995231647 /
      381469726562500000000000000000000 : ℝ) * (t - (-51 / 80 : ℝ)) ^ 13 * ((-14 / 25 :
      ℝ) - t) ^ 4 + (969826750595155035905308202778673 / 154495239257812500000000000000000000 : ℝ) *
      (t - (-51 / 80 : ℝ)) ^ 14 * ((-14 / 25 : ℝ) - t) ^ 3 + (56345041538823717851843576841743 /
      60349702835083007812500000000000000 : ℝ) * (t - (-51 / 80 : ℝ)) ^ 15 * ((-14 / 25 :
      ℝ) - t) ^ 2 + (1142656755524893939078511290271 / 12572854757308959960937500000000000 : ℝ) * (t
      - (-51 / 80 : ℝ)) ^ 16 * ((-14 / 25 :
      ℝ) - t) ^ 1 + (191616116288451775355982687233 / 41909515857696533203125000000000000 : ℝ) * (t
      - (-51 / 80 : ℝ)) ^ 17 * ((-14 / 25 : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 /
      171798691840000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_leaf3 (t : ℝ) (h1 : (-14 / 25 : ℝ) ≤ t) (h2 : t ≤ (-193 / 400 :
    ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-14 / 25 : ℝ) := by linarith
  have hb : 0 ≤ (-193 / 400 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 171798691840000000000000000000000000000000000 :
      ℝ) = (191616116288451775355982687233 / 41909515857696533203125000000000000 : ℝ) * (t - (-14 /
      25 : ℝ)) ^ 0 * ((-193 / 400 : ℝ) - t) ^ 17 + (507392269135821355970320074691 /
      7858034223318099975585937500000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 1 * ((-193 / 400 :
      ℝ) - t) ^ 16 + (773434118648039788806171013174007 / 1508742570877075195312500000000000000 : ℝ)
      * (t - (-14 / 25 : ℝ)) ^ 2 * ((-193 / 400 : ℝ) -
      t) ^ 15 + (57560164973228573262890321429093011 / 19311904907226562500000000000000000000 : ℝ) *
      (t - (-14 / 25 : ℝ)) ^ 3 * ((-193 / 400 : ℝ) - t) ^ 14 + (253261913055463334355001172197886707
      / 19311904907226562500000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 4 * ((-193 / 400 :
      ℝ) - t) ^ 13 + (490834747716341314135889606620271463583 /
      11329650878906250000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 5 * ((-193 / 400 :
      ℝ) - t) ^ 12 + (152391215348344005355150550632311049489 /
      1416206359863281250000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 6 * ((-193 / 400 :
      ℝ) - t) ^ 11 + (36757065287234417608333062237243880694387 /
      181274414062500000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 7 * ((-193 / 400 :
      ℝ) - t) ^ 10 + (42436262847429914489625812840003699983459 /
      145019531250000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 8 * ((-193 / 400 :
      ℝ) - t) ^ 9 + (3019676182435798201612470940159043983014757 /
      9281250000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 9 * ((-193 / 400 :
      ℝ) - t) ^ 8 + (479487477890084497255189787236780863047123 /
      1718750000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 10 * ((-193 / 400 :
      ℝ) - t) ^ 7 + (1635517892140022259207821741795864872942192463 /
      8910000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 11 * ((-193 / 400
      : ℝ) - t) ^ 6 + (1631511459877268250757224947378007897174040741 /
      17820000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 12 * ((-193 /
      400 : ℝ) - t) ^ 5 + (3862870414252261456521428014611376459709675143 /
      114048000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 13 * ((-193 /
      400 : ℝ) - t) ^ 4 + (85214114425456227002440745745726877087750003 /
      9504000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 14 * ((-193 / 400
      : ℝ) - t) ^ 3 + (405306825073440155473593677323346548914710237 /
      253440000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 15 * ((-193 /
      400 : ℝ) - t) ^ 2 + (42238645020001214795383008144025998031776917 /
      245760000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 16 * ((-193 /
      400 : ℝ) - t) ^ 1 + (243808306857445803632222038612566075256623963 /
      28835840000000000000000000000000000000000000000000 : ℝ) * (t - (-14 / 25 : ℝ)) ^ 17 * ((-193 /
      400 : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 /
      171798691840000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_leaf4 (t : ℝ) (h1 : (-193 / 400 : ℝ) ≤ t) (h2 : t ≤ (-81 / 200 :
    ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-193 / 400 : ℝ) := by linarith
  have hb : 0 ≤ (-81 / 200 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 171798691840000000000000000000000000000000000 :
      ℝ) = (243808306857445803632222038612566075256623963 /
      28835840000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 0 * ((-81 /
      200 : ℝ) - t) ^ 17 + (5000222126209522181255914535892294184495084721 /
      43253760000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 1 * ((-81 /
      200 : ℝ) - t) ^ 16 + (5668480210418010106960512981978245157977769571 /
      8110080000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 2 * ((-81 /
      200 : ℝ) - t) ^ 15 + (554865821886892893027273561906728313523548811 /
      221184000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 3 * ((-81 /
      200 : ℝ) - t) ^ 14 + (47333864013104613761981415897218389481267082397 /
      7299072000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 4 * ((-81 /
      200 : ℝ) - t) ^ 13 + (291424404899567723164906864534874953961567763337 /
      18247680000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 5 * ((-81 /
      200 : ℝ) - t) ^ 12 + (206177062354045723657463059265891009980930487929 /
      4561920000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 6 * ((-81 /
      200 : ℝ) - t) ^ 11 + (94486875093791123051515432221069593249279739863 /
      760320000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 7 * ((-81 /
      200 : ℝ) - t) ^ 10 + (83564937927055847245425513169450768953794906471 /
      304128000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 8 * ((-81 /
      200 : ℝ) - t) ^ 9 + (70045176119907383102328661437616136448436299607 /
      152064000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 9 * ((-81 /
      200 : ℝ) - t) ^ 8 + (5029082491338076184026321462863117889842574229 /
      8640000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 10 * ((-81 /
      200 : ℝ) - t) ^ 7 + (2399927992930317084450568574780894536378769641 /
      4320000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 11 * ((-81 /
      200 : ℝ) - t) ^ 6 + (2107275939804511072719250243695494965981831163 /
      5280000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 12 * ((-81 /
      200 : ℝ) - t) ^ 5 + (3034899411940965879775402334134550731270480109 /
      14256000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 13 * ((-81 /
      200 : ℝ) - t) ^ 4 + (26536969497468790270716438572014418240454289 /
      324000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 14 * ((-81 / 200
      : ℝ) - t) ^ 3 + (191703965080851564098477363722860707923782443 /
      8910000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 15 * ((-81 /
      200 : ℝ) - t) ^ 2 + (4564594123174864867669876981150024026974753 /
      1320000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 16 * ((-81 /
      200 : ℝ) - t) ^ 1 + (169460393310681767644295355975269750453153 /
      660000000000000000000000000000000000000000000 : ℝ) * (t - (-193 / 400 : ℝ)) ^ 17 * ((-81 / 200
      : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 /
      171798691840000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_leaf5 (t : ℝ) (h1 : (-81 / 200 : ℝ) ≤ t) (h2 : t ≤ (-1 / 4 : ℝ)) : 0 ≤ topPB1 t := by
  have ha : 0 ≤ t - (-81 / 200 : ℝ) := by linarith
  have hb : 0 ≤ (-1 / 4 : ℝ) - t := by linarith
  have e : topPB1 t * (22550116774162743178682911 / 1310720000000000000000000000000000000000 :
      ℝ) = (169460393310681767644295355975269750453153 /
      660000000000000000000000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 0 * ((-1 / 4 :
      ℝ) - t) ^ 17 + (81557718713398105643783723471774664922721 /
      13200000000000000000000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 1 * ((-1 / 4 :
      ℝ) - t) ^ 16 + (60912240757179935069816563324158461870339 /
      891000000000000000000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 2 * ((-1 / 4 :
      ℝ) - t) ^ 15 + (1647700478082480334342619812453906178963 /
      3564000000000000000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 3 * ((-1 / 4 :
      ℝ) - t) ^ 14 + (305427023180994447153780307237146207737 /
      142560000000000000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 4 * ((-1 / 4 :
      ℝ) - t) ^ 13 + (34347824826640401144266891064895232279 / 4752000000000000000000000000000000000
      : ℝ) * (t - (-81 / 200 : ℝ)) ^ 5 * ((-1 / 4 :
      ℝ) - t) ^ 12 + (874535223038888344890185429410727087 / 47520000000000000000000000000000000 :
      ℝ) * (t - (-81 / 200 : ℝ)) ^ 6 * ((-1 / 4 :
      ℝ) - t) ^ 11 + (3123989125283374799104470418679753 / 86400000000000000000000000000000 : ℝ) *
      (t - (-81 / 200 : ℝ)) ^ 7 * ((-1 / 4 : ℝ) - t) ^ 10 + (844688539435989554452215983870287 /
      15206400000000000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 8 * ((-1 / 4 :
      ℝ) - t) ^ 9 + (9285629392294829663817319014161 / 138240000000000000000000000000 : ℝ) * (t -
      (-81 / 200 : ℝ)) ^ 9 * ((-1 / 4 :
      ℝ) - t) ^ 8 + (486475581440009457278209425959 / 7603200000000000000000000000 : ℝ) * (t - (-81
      / 200 : ℝ)) ^ 10 * ((-1 / 4 : ℝ) - t) ^ 7 + (396239308293194213783803231 /
      8294400000000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 11 * ((-1 / 4 :
      ℝ) - t) ^ 6 + (504249851728598912231552269 / 18247680000000000000000000 : ℝ) * (t - (-81 / 200
      : ℝ)) ^ 12 * ((-1 / 4 : ℝ) - t) ^ 5 + (22137147527602574228228761 / 1824768000000000000000000
      : ℝ) * (t - (-81 / 200 : ℝ)) ^ 13 * ((-1 / 4 :
      ℝ) - t) ^ 4 + (2639543207103219434261 / 675840000000000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^
      14 * ((-1 / 4 : ℝ) - t) ^ 3 + (35249393214067144643 / 40550400000000000000 : ℝ) * (t - (-81 /
      200 : ℝ)) ^ 15 * ((-1 / 4 : ℝ) - t) ^ 2 + (51680454916008833 / 432537600000000000 : ℝ) * (t -
      (-81 / 200 : ℝ)) ^ 16 * ((-1 / 4 :
      ℝ) - t) ^ 1 + (550716659727699 / 72089600000000000 : ℝ) * (t - (-81 / 200 : ℝ)) ^ 17 * ((-1 /
      4 : ℝ) - t) ^ 0 := by
    unfold topPB1; ring
  have hpos : 0 ≤ topPB1 t * (22550116774162743178682911 / 1310720000000000000000000000000000000000
      : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB1_nonneg (t : ℝ) (h1 : (-87 / 100 : ℝ) ≤ t) (h2 : t ≤ (-1 / 4 :
    ℝ)) : 0 ≤ topPB1 t := by
  by_cases c0 : t ≤ (-143 / 200 : ℝ)
  · exact topPB1_leaf0 t h1 c0
  by_cases c1 : t ≤ (-51 / 80 : ℝ)
  · exact topPB1_leaf1 t (not_le.mp c0).le c1
  by_cases c2 : t ≤ (-14 / 25 : ℝ)
  · exact topPB1_leaf2 t (not_le.mp c1).le c2
  by_cases c3 : t ≤ (-193 / 400 : ℝ)
  · exact topPB1_leaf3 t (not_le.mp c2).le c3
  by_cases c4 : t ≤ (-81 / 200 : ℝ)
  · exact topPB1_leaf4 t (not_le.mp c3).le c4
  exact topPB1_leaf5 t (not_le.mp c4).le h2

/-- `𝓗 − Σ_k z_k Z_k − (w_E/4) t² − μ_𝖡`, in powers of `t`. -/
def topPB2 (t : ℝ) : ℝ :=
  (37909049 / 6600000000000 : ℝ) * t ^ 0 + (-1616651 / 500000000 : ℝ) * t ^ 1 + (1550619444637 /
      1113750000000 : ℝ) * t ^ 2 + (55890761597 / 8100000000 : ℝ) * t ^ 3 + (-76763972869 /
      17402343750 : ℝ) * t ^ 4 + (-65358999179 / 1012500000 : ℝ) * t ^ 5 + (-59678656291 /
      1740234375 : ℝ) * t ^ 6 + (13730694481 / 63281250 : ℝ) * t ^ 7 + (221301129517 / 1740234375 :
      ℝ) * t ^ 8 + (-1065582727 / 2343750 : ℝ) * t ^ 9 + (-731419092 / 21484375 : ℝ) * t ^ 10 +
      (5579584882 / 5859375 : ℝ) * t ^ 11 + (0 : ℝ) * t ^ 12 + (-432109608 / 390625 :
      ℝ) * t ^ 13 + (0 : ℝ) * t ^ 14 + (1316905472 / 1953125 : ℝ) * t ^ 15 + (0 : ℝ) * t ^ 16 +
      (-329226368 / 1953125 : ℝ) * t ^ 17

theorem topPB2_leaf0 (t : ℝ) (h1 : (-1 / 4 : ℝ) ≤ t) (h2 : t ≤ (0 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (-1 / 4 : ℝ) := by linarith
  have hb : 0 ≤ (0 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 17179869184 : ℝ) = (550716659727699 / 72089600000000000 : ℝ) * (t - (-1 /
      4 : ℝ)) ^ 0 * ((0 : ℝ) - t) ^ 17 + (495463280461141 / 3379200000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 1 * ((0 : ℝ) - t) ^ 16 + (26315555547675253 / 20275200000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 2 * ((0 : ℝ) - t) ^ 15 + (4750365975792521 / 675840000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^
      3 * ((0 : ℝ) - t) ^ 14 + (1900755295022132899 / 72990720000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 4 * ((0 : ℝ) - t) ^ 13 + (289954714699190819 / 4147200000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 5 * ((0 : ℝ) - t) ^ 12 + (12822103687328874431 / 91238400000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 6 * ((0 : ℝ) - t) ^ 11 + (818779414495722997 / 3801600000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 7 * ((0 : ℝ) - t) ^ 10 + (385928189047456357 / 1520640000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 8 * ((0 : ℝ) - t) ^ 9 + (43721116195008647 / 190080000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^
      9 * ((0 : ℝ) - t) ^ 8 + (6873045321098029 / 43200000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 10 * ((0 : ℝ) - t) ^ 7 + (9805520730512537 / 118800000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^
      11 * ((0 : ℝ) - t) ^ 6 + (14791453201911809 / 475200000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 12 * ((0 : ℝ) - t) ^ 5 + (575682408621307 / 71280000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^
      13 * ((0 : ℝ) - t) ^ 4 + (185089368022577 / 142560000000000 : ℝ) * (t - (-1 / 4 :
      ℝ)) ^ 14 * ((0 : ℝ) - t) ^ 3 + (8975047069949 / 89100000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^ 15
      * ((0 : ℝ) - t) ^ 2 + (5979402133 / 6600000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^ 16 * ((0 : ℝ) -
      t) ^ 1 + (37909049 / 6600000000000 : ℝ) * (t - (-1 / 4 : ℝ)) ^ 17 * ((0 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 17179869184 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_leaf1 (t : ℝ) (h1 : (0 : ℝ) ≤ t) (h2 : t ≤ (1 / 64 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (0 : ℝ) := by linarith
  have hb : 0 ≤ (1 / 64 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 5070602400912917605986812821504 : ℝ) = (37909049 / 6600000000000 :
      ℝ) * (t - (0 : ℝ)) ^ 0 * ((1 / 64 : ℝ) - t) ^ 17 + (1244078257 / 26400000000000 : ℝ) * (t - (0
      : ℝ)) ^ 1 * ((1 / 64 : ℝ) - t) ^ 16 + (648488679379 / 2073600000000000 : ℝ) * (t - (0 : ℝ)) ^
      2 * ((1 / 64 : ℝ) - t) ^ 15 + (1733229704352967 / 583925760000000000 : ℝ) * (t - (0 :
      ℝ)) ^ 3 * ((1 / 64 : ℝ) - t) ^ 14 + (57952219734289 / 2703360000000000 : ℝ) * (t - (0 : ℝ)) ^
      4 * ((1 / 64 : ℝ) - t) ^ 13 + (150447917596899365227 / 1494849945600000000000 : ℝ) * (t - (0 :
      ℝ)) ^ 5 * ((1 / 64 : ℝ) - t) ^ 12 + (968491085696764198813 / 2989699891200000000000 : ℝ) * (t
      - (0 : ℝ)) ^ 6 * ((1 / 64 :
      ℝ) - t) ^ 11 + (8745341960577390010799 / 11596411699200000000000 : ℝ) * (t - (0 : ℝ)) ^ 7 *
      ((1 / 64 : ℝ) - t) ^ 10 + (357958226356105869107929 / 272129127874560000000000 : ℝ) * (t - (0
      : ℝ)) ^ 8 * ((1 / 64 : ℝ) - t) ^ 9 + (61145006567213991923461489 / 34832528367943680000000000
      : ℝ) * (t - (0 : ℝ)) ^ 9 * ((1 / 64 :
      ℝ) - t) ^ 8 + (2523099313651351300173230699 / 1393301134717747200000000000 : ℝ) * (t - (0 :
      ℝ)) ^ 10 * ((1 / 64 : ℝ) - t) ^ 7 + (2321399596287713339968401918521 /
      1605082907194844774400000000000 : ℝ) * (t - (0 : ℝ)) ^ 11 * ((1 / 64 :
      ℝ) - t) ^ 6 + (712588149163437389997526634219 / 802541453597422387200000000000 : ℝ) * (t - (0
      : ℝ)) ^ 12 * ((1 / 64 : ℝ) - t) ^ 5 + (15041677700569694849486936192681 /
      36524553265944912199680000000000 : ℝ) * (t - (0 : ℝ)) ^ 13 * ((1 / 64 :
      ℝ) - t) ^ 4 + (11485822606121552791028608934897 / 82180244848376052449280000000000 : ℝ) * (t -
      (0 : ℝ)) ^ 14 * ((1 / 64 :
      ℝ) - t) ^ 3 + (3448101144424151243983274050450451 / 105190713405921347135078400000000000 : ℝ)
      * (t - (0 : ℝ)) ^ 15 * ((1 / 64 : ℝ) - t) ^ 2 + (83315506149016756694353955045297 /
      17531785567653557855846400000000000 : ℝ) * (t - (0 : ℝ)) ^ 16 * ((1 / 64 :
      ℝ) - t) ^ 1 + (61493794852784360148801685705118021 / 191493849826957261273458278400000000000 :
      ℝ) * (t - (0 : ℝ)) ^ 17 * ((1 / 64 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 5070602400912917605986812821504 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_leaf2 (t : ℝ) (h1 : (1 / 64 : ℝ) ≤ t) (h2 : t ≤ (1 / 32 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (1 / 64 : ℝ) := by linarith
  have hb : 0 ≤ (1 / 32 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 5070602400912917605986812821504 :
      ℝ) = (61493794852784360148801685705118021 / 191493849826957261273458278400000000000 : ℝ) * (t
      - (1 / 64 : ℝ)) ^ 0 * ((1 / 32 :
      ℝ) - t) ^ 17 + (1771142284746511825908590771498873023 /
      287240774740435891910187417600000000000 : ℝ) * (t - (1 / 64 : ℝ)) ^ 1 * ((1 / 32 :
      ℝ) - t) ^ 16 + (2983730881948229289604323029940811837 / 53857645263831729733160140800000000000
      : ℝ) * (t - (1 / 64 : ℝ)) ^ 2 * ((1 / 32 :
      ℝ) - t) ^ 15 + (66669113011492258187578365762329029 / 215430581055326918932640563200000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 3 * ((1 / 32 :
      ℝ) - t) ^ 14 + (6485765324609099148604253855068126123 / 5385764526383172973316014080000000000
      : ℝ) * (t - (1 / 64 : ℝ)) ^ 4 * ((1 / 32 :
      ℝ) - t) ^ 13 + (1413974830903152121935677572755543503 / 408012464119937346463334400000000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 5 * ((1 / 32 :
      ℝ) - t) ^ 12 + (8572016956412749494398863882367213029 / 1122034276329827702774169600000000000
      : ℝ) * (t - (1 / 64 : ℝ)) ^ 6 * ((1 / 32 :
      ℝ) - t) ^ 11 + (7395301101627307810557434038494777521 / 561017138164913851387084800000000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 7 * ((1 / 32 :
      ℝ) - t) ^ 10 + (161824150748713601801811219998181977 / 8976274210638621622193356800000000 : ℝ)
      * (t - (1 / 64 : ℝ)) ^ 8 * ((1 / 32 : ℝ) - t) ^ 9 + (2205813467232965981869970942871155377 /
      112203427632982770277416960000000000 : ℝ) * (t - (1 / 64 : ℝ)) ^ 9 * ((1 / 32 :
      ℝ) - t) ^ 8 + (1198976901271916768378872389545369777 / 70127142270614231423385600000000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 10 * ((1 / 32 :
      ℝ) - t) ^ 7 + (1240582552612351920206955958158305711 / 105190713405921347135078400000000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 11 * ((1 / 32 :
      ℝ) - t) ^ 6 + (670566176243872105671142794526244783 / 105190713405921347135078400000000000 :
      ℝ) * (t - (1 / 64 : ℝ)) ^ 12 * ((1 / 32 :
      ℝ) - t) ^ 5 + (101130829416303326509905388713481 / 38251168511244126230937600000000 : ℝ) * (t
      - (1 / 64 : ℝ)) ^ 13 * ((1 / 32 :
      ℝ) - t) ^ 4 + (21585929969169382517951291583199 / 26563311466141754327040000000000 : ℝ) * (t -
      (1 / 64 : ℝ)) ^ 14 * ((1 / 32 :
      ℝ) - t) ^ 3 + (11584844441256244869571538290399 / 66408278665354385817600000000000 : ℝ) * (t -
      (1 / 64 : ℝ)) ^ 15 * ((1 / 32 :
      ℝ) - t) ^ 2 + (2068125187312416117208187754229 / 88544371553805847756800000000000 : ℝ) * (t -
      (1 / 64 : ℝ)) ^ 16 * ((1 / 32 :
      ℝ) - t) ^ 1 + (21674794230282514320852411447 / 14757395258967641292800000000000 : ℝ) * (t - (1
      / 64 : ℝ)) ^ 17 * ((1 / 32 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 5070602400912917605986812821504 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_leaf3 (t : ℝ) (h1 : (1 / 32 : ℝ) ≤ t) (h2 : t ≤ (1 / 16 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (1 / 32 : ℝ) := by linarith
  have hb : 0 ≤ (1 / 16 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 38685626227668133590597632 : ℝ) = (21674794230282514320852411447 /
      14757395258967641292800000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 0 * ((1 / 16 :
      ℝ) - t) ^ 17 + (624059164960404286941115598581 / 22136092888451461939200000000000 : ℝ) * (t -
      (1 / 32 : ℝ)) ^ 1 * ((1 / 16 :
      ℝ) - t) ^ 16 + (1051195681182944244909482319199 / 4150517416584649113600000000000 : ℝ) * (t -
      (1 / 32 : ℝ)) ^ 2 * ((1 / 16 :
      ℝ) - t) ^ 15 + (23490523975640912368853283127 / 16602069666338596454400000000 : ℝ) * (t - (1 /
      32 : ℝ)) ^ 3 * ((1 / 16 : ℝ) - t) ^ 14 + (20572988305586427477481938406369 /
      3735465674926184202240000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 4 * ((1 / 16 :
      ℝ) - t) ^ 13 + (1628848803900449907353131179001007 / 102725306060470065561600000000000 : ℝ) *
      (t - (1 / 32 : ℝ)) ^ 5 * ((1 / 16 : ℝ) - t) ^ 12 + (898227296473443244647434632990511 /
      25681326515117516390400000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 6 * ((1 / 16 :
      ℝ) - t) ^ 11 + (258491163489888375743868209194033 / 4280221085852919398400000000000 : ℝ) * (t
      - (1 / 32 : ℝ)) ^ 7 * ((1 / 16 :
      ℝ) - t) ^ 10 + (5660873720778434218538709417049 / 68483537373646710374400000000 : ℝ) * (t - (1
      / 32 : ℝ)) ^ 8 * ((1 / 16 : ℝ) - t) ^ 9 + (77231383717214854213065418379441 /
      856044217170583879680000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 9 * ((1 / 16 :
      ℝ) - t) ^ 8 + (3819932056901672597466490355251 / 48638875975601356800000000000 : ℝ) * (t - (1
      / 32 : ℝ)) ^ 10 * ((1 / 16 : ℝ) - t) ^ 7 + (14506934428489765512042755279461 /
      267513817865807462400000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 11 * ((1 / 16 :
      ℝ) - t) ^ 6 + (7849480747730817583353475674853 / 267513817865807462400000000000 : ℝ) * (t - (1
      / 32 : ℝ)) ^ 12 * ((1 / 16 : ℝ) - t) ^ 5 + (39107188362208149485127478627 /
      3210165814389689548800000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 13 * ((1 / 16 :
      ℝ) - t) ^ 4 + (75205919710379503248300281533 / 20063536339935559680000000000 : ℝ) * (t - (1 /
      32 : ℝ)) ^ 14 * ((1 / 16 : ℝ) - t) ^ 3 + (40405364812478992526101160893 /
      50158840849838899200000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 15 * ((1 / 16 :
      ℝ) - t) ^ 2 + (2406966843984965020497852821 / 22292818155483955200000000000 : ℝ) * (t - (1 /
      32 : ℝ)) ^ 16 * ((1 / 16 : ℝ) - t) ^ 1 + (8417585956426909000923741 /
      1238489897526886400000000000 : ℝ) * (t - (1 / 32 : ℝ)) ^ 17 * ((1 / 16 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 38685626227668133590597632 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_leaf4 (t : ℝ) (h1 : (1 / 16 : ℝ) ≤ t) (h2 : t ≤ (1 / 8 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (1 / 16 : ℝ) := by linarith
  have hb : 0 ≤ (1 / 8 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 295147905179352825856 : ℝ) = (8417585956426909000923741 /
      1238489897526886400000000000 : ℝ) * (t - (1 / 16 : ℝ)) ^ 0 * ((1 / 8 :
      ℝ) - t) ^ 17 + (728352555007493105463072149 / 5573204538870988800000000000 : ℝ) * (t - (1 / 16
      : ℝ)) ^ 1 * ((1 / 8 : ℝ) - t) ^ 16 + (3687074498822391166916257693 /
      3134927553114931200000000000 : ℝ) * (t - (1 / 16 : ℝ)) ^ 2 * ((1 / 8 :
      ℝ) - t) ^ 15 + (37515565426320407388581131 / 5699868278390784000000000 : ℝ) * (t - (1 / 16 :
      ℝ)) ^ 3 * ((1 / 8 : ℝ) - t) ^ 14 + (8044621236287480270126914987 / 313492755311493120000000000
      : ℝ) * (t - (1 / 16 : ℝ)) ^ 4 * ((1 / 8 :
      ℝ) - t) ^ 13 + (19330192478987323125661480037 / 261243962759577600000000000 : ℝ) * (t - (1 /
      16 : ℝ)) ^ 5 * ((1 / 8 : ℝ) - t) ^ 12 + (10674360190897489790053693381 /
      65310990689894400000000000 : ℝ) * (t - (1 / 16 : ℝ)) ^ 6 * ((1 / 8 :
      ℝ) - t) ^ 11 + (838798658455700848498488979 / 2968681394995200000000000 : ℝ) * (t - (1 / 16 :
      ℝ)) ^ 7 * ((1 / 8 : ℝ) - t) ^ 10 + (1011354690648429384658131133 / 2612439627595776000000000 :
      ℝ) * (t - (1 / 16 : ℝ)) ^ 8 * ((1 / 8 :
      ℝ) - t) ^ 9 + (2761833570592163385474344113 / 6531099068989440000000000 : ℝ) * (t - (1 / 16 :
      ℝ)) ^ 9 * ((1 / 8 : ℝ) - t) ^ 8 + (1503508502035000976567063953 / 4081936918118400000000000 :
      ℝ) * (t - (1 / 16 : ℝ)) ^ 10 * ((1 / 8 :
      ℝ) - t) ^ 7 + (1557762489227989017162040079 / 6122905377177600000000000 : ℝ) * (t - (1 / 16 :
      ℝ)) ^ 11 * ((1 / 8 : ℝ) - t) ^ 6 + (842945714140638303840973487 / 6122905377177600000000000 :
      ℝ) * (t - (1 / 16 : ℝ)) ^ 12 * ((1 / 8 :
      ℝ) - t) ^ 5 + (6998056654911402632918383 / 122458107543552000000000 : ℝ) * (t - (1 / 16 : ℝ))
      ^ 13 * ((1 / 8 : ℝ) - t) ^ 4 + (896747118163421336137823 / 51024211476480000000000 : ℝ) * (t -
      (1 / 16 : ℝ)) ^ 14 * ((1 / 8 :
      ℝ) - t) ^ 3 + (160470082205191922237621 / 42520176230400000000000 : ℝ) * (t - (1 / 16 : ℝ)) ^
      15 * ((1 / 8 : ℝ) - t) ^ 2 + (28646407128675594093191 / 56693568307200000000000 : ℝ) * (t - (1
      / 16 : ℝ)) ^ 16 * ((1 / 8 : ℝ) - t) ^ 1 + (300119235624558098013 / 9448928051200000000000 : ℝ)
      * (t - (1 / 16 : ℝ)) ^ 17 * ((1 / 8 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 295147905179352825856 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_leaf5 (t : ℝ) (h1 : (1 / 8 : ℝ) ≤ t) (h2 : t ≤ (1 / 4 : ℝ)) : 0 ≤ topPB2 t := by
  have ha : 0 ≤ t - (1 / 8 : ℝ) := by linarith
  have hb : 0 ≤ (1 / 4 : ℝ) - t := by linarith
  have e : topPB2 t * (1 / 2251799813685248 : ℝ) = (300119235624558098013 / 9448928051200000000000 :
      ℝ) * (t - (1 / 8 : ℝ)) ^ 0 * ((1 / 4 :
      ℝ) - t) ^ 17 + (8635917960940897451399 / 14173392076800000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 1
      * ((1 / 4 : ℝ) - t) ^ 16 + (14524735336011932381021 / 2657511014400000000000 : ℝ) * (t - (1 /
      8 : ℝ)) ^ 2 * ((1 / 4 : ℝ) - t) ^ 15 + (4856146405093492707691 / 159450660864000000000 : ℝ) *
      (t - (1 / 8 : ℝ)) ^ 3 * ((1 / 4 : ℝ) - t) ^ 14 + (282472570994117832910271 /
      2391759912960000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 4 * ((1 / 4 :
      ℝ) - t) ^ 13 + (2022907772232285510782723 / 5979399782400000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^
      5 * ((1 / 4 : ℝ) - t) ^ 12 + (1108362017607423470470379 / 1494849945600000000000 : ℝ) * (t -
      (1 / 8 : ℝ)) ^ 6 * ((1 / 4 :
      ℝ) - t) ^ 11 + (11719897578419992614831 / 9227468800000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 7 *
      ((1 / 4 : ℝ) - t) ^ 10 + (34319867990849624694629 / 19931332608000000000 : ℝ) * (t - (1 / 8 :
      ℝ)) ^ 8 * ((1 / 4 : ℝ) - t) ^ 9 + (92597381998973973939929 / 49828331520000000000 : ℝ) * (t -
      (1 / 8 : ℝ)) ^ 9 * ((1 / 4 :
      ℝ) - t) ^ 8 + (49726520281463893097729 / 31142707200000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 10 *
      ((1 / 4 : ℝ) - t) ^ 7 + (16913454906798239586229 / 15571353600000000000 : ℝ) * (t - (1 / 8 :
      ℝ)) ^ 11 * ((1 / 4 : ℝ) - t) ^ 6 + (8998218336134087277017 / 15571353600000000000 : ℝ) * (t -
      (1 / 8 : ℝ)) ^ 12 * ((1 / 4 :
      ℝ) - t) ^ 5 + (219939113902290157499 / 934281216000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 13 * ((1
      / 4 : ℝ) - t) ^ 4 + (82822433190835820377 / 1167851520000000000 : ℝ) * (t - (1 / 8 : ℝ)) ^ 14
      * ((1 / 4 : ℝ) - t) ^ 3 + (43468237875532004377 / 2919628800000000000 : ℝ) * (t - (1 / 8 :
      ℝ)) ^ 15 * ((1 / 4 : ℝ) - t) ^ 2 + (7570662443925409007 / 3892838400000000000 : ℝ) * (t - (1 /
      8 : ℝ)) ^ 16 * ((1 / 4 : ℝ) - t) ^ 1 + (77216155255608341 / 648806400000000000 : ℝ) * (t - (1
      / 8 : ℝ)) ^ 17 * ((1 / 4 : ℝ) - t) ^ 0 := by
    unfold topPB2; ring
  have hpos : 0 ≤ topPB2 t * (1 / 2251799813685248 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB2_nonneg (t : ℝ) (h1 : (-1 / 4 : ℝ) ≤ t) (h2 : t ≤ (1 / 4 : ℝ)) : 0 ≤ topPB2 t := by
  by_cases c0 : t ≤ (0 : ℝ)
  · exact topPB2_leaf0 t h1 c0
  by_cases c1 : t ≤ (1 / 64 : ℝ)
  · exact topPB2_leaf1 t (not_le.mp c0).le c1
  by_cases c2 : t ≤ (1 / 32 : ℝ)
  · exact topPB2_leaf2 t (not_le.mp c1).le c2
  by_cases c3 : t ≤ (1 / 16 : ℝ)
  · exact topPB2_leaf3 t (not_le.mp c2).le c3
  by_cases c4 : t ≤ (1 / 8 : ℝ)
  · exact topPB2_leaf4 t (not_le.mp c3).le c4
  exact topPB2_leaf5 t (not_le.mp c4).le h2

/-- `𝓗 − Σ_k z_k Z_k − (w_E/4)(t − ½)² − μ_𝖡`, in powers of `t`. -/
def topPB3 (t : ℝ) : ℝ :=
  (37909049 / 6600000000000 : ℝ) * t ^ 0 + (-1616651 / 500000000 : ℝ) * t ^ 1 + (1550619444637 /
      1113750000000 : ℝ) * t ^ 2 + (55890761597 / 8100000000 : ℝ) * t ^ 3 + (-76763972869 /
      17402343750 : ℝ) * t ^ 4 + (-65358999179 / 1012500000 : ℝ) * t ^ 5 + (-59678656291 /
      1740234375 : ℝ) * t ^ 6 + (13730694481 / 63281250 : ℝ) * t ^ 7 + (221301129517 / 1740234375 :
      ℝ) * t ^ 8 + (-1065582727 / 2343750 : ℝ) * t ^ 9 + (-731419092 / 21484375 : ℝ) * t ^ 10 +
      (5579584882 / 5859375 : ℝ) * t ^ 11 + (0 : ℝ) * t ^ 12 + (-432109608 / 390625 :
      ℝ) * t ^ 13 + (0 : ℝ) * t ^ 14 + (1316905472 / 1953125 : ℝ) * t ^ 15 + (0 : ℝ) * t ^ 16 +
      (-329226368 / 1953125 : ℝ) * t ^ 17

theorem topPB3_leaf0 (t : ℝ) (h1 : (1 / 4 : ℝ) ≤ t) (h2 : t ≤ (1897 / 5000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (1 / 4 : ℝ) := by linarith
  have hb : 0 ≤ (1897 / 5000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      762939453125000000000000000000000000000000000000000000000000000 : ℝ) = (77216155255608341 /
      648806400000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 0 * ((1897 / 5000 :
      ℝ) - t) ^ 17 + (204804569850556358687 / 97320960000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 1 *
      ((1897 / 5000 : ℝ) - t) ^ 16 + (3977940630363135444085973 / 228096000000000000000000 : ℝ) * (t
      - (1 / 4 : ℝ)) ^ 2 * ((1897 / 5000 :
      ℝ) - t) ^ 15 + (25647146360596794311988554641 / 285120000000000000000000000 : ℝ) * (t - (1 / 4
      : ℝ)) ^ 3 * ((1897 / 5000 : ℝ) - t) ^ 14 + (230505431025106167184146087118471 /
      712800000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 4 * ((1897 / 5000 :
      ℝ) - t) ^ 13 + (1891553678109919201811854784811883 / 2200000000000000000000000000000 : ℝ) * (t
      - (1 / 4 : ℝ)) ^ 5 * ((1897 / 5000 :
      ℝ) - t) ^ 12 + (1181535074601868778953924137161878267 / 675000000000000000000000000000000 : ℝ)
      * (t - (1 / 4 : ℝ)) ^ 6 * ((1897 / 5000 : ℝ) -
      t) ^ 11 + (25863703162890769094297997746807433030349 / 9281250000000000000000000000000000000 :
      ℝ) * (t - (1 / 4 : ℝ)) ^ 7 * ((1897 / 5000 :
      ℝ) - t) ^ 10 + (814756460709586182870413479041715323381491461 /
      232031250000000000000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 8 * ((1897 / 5000 :
      ℝ) - t) ^ 9 + (204264270155843377731534806430865876810538264713 /
      58007812500000000000000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 9 * ((1897 / 5000 :
      ℝ) - t) ^ 8 + (84883906389093328236690482620556548520419597546607 /
      30212402343750000000000000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 10 * ((1897 / 5000
      : ℝ) - t) ^ 7 + (602576377801777399600904277535696795072202565704632907 /
      339889526367187500000000000000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 11 * ((1897 /
      5000 : ℝ) - t) ^ 6 + (742303474102304943619493405287859886613643033569545589403 /
      849723815917968750000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 : ℝ)) ^ 12 * ((1897
      / 5000 : ℝ) - t) ^ 5 + (6352864878781430223543999939105731195504612698193026361101 /
      19311904907226562500000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 :
      ℝ)) ^ 13 * ((1897 / 5000 : ℝ) - t) ^ 4 +
      (367645776660127867194379247068611838227634082374666414488221 /
      4023313522338867187500000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 :
      ℝ)) ^ 14 * ((1897 / 5000 : ℝ) - t) ^ 3 +
      (147814469679908143105749068042793645505859321399427291165646327 /
      8381903171539306640625000000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 :
      ℝ)) ^ 15 * ((1897 / 5000 : ℝ) - t) ^ 2 +
      (58949559207303669178044578167820307377022467492914467362028060349 /
      27939677238464355468750000000000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 :
      ℝ)) ^ 16 * ((1897 / 5000 : ℝ) - t) ^ 1 +
      (1370854689212814167036669072336374036635531248621706401542514156903 /
      11641532182693481445312500000000000000000000000000000000000000000000 : ℝ) * (t - (1 / 4 :
      ℝ)) ^ 17 * ((1897 / 5000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      762939453125000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf1 (t : ℝ) (h1 : (1897 / 5000 : ℝ) ≤ t) (h2 : t ≤ (4441 / 10000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (1897 / 5000 : ℝ) := by linarith
  have hb : 0 ≤ (4441 / 10000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      100000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (1370854689212814167036669072336374036635531248621706401542514156903 /
      11641532182693481445312500000000000000000000000000000000000000000000 : ℝ) * (t - (1897 / 5000
      : ℝ)) ^ 0 * ((4441 / 10000 : ℝ) - t) ^ 17 +
      (136053818440430981084054645357689843383958196672977995233469590569909 /
      69849193096160888671875000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 / 5000
      : ℝ)) ^ 1 * ((4441 / 10000 : ℝ) - t) ^ 16 +
      (792261933756569025106223222648095203567026200448119341724733022140431 /
      52386894822120666503906250000000000000000000000000000000000000000000 : ℝ) * (t - (1897 / 5000
      : ℝ)) ^ 2 * ((4441 / 10000 : ℝ) - t) ^ 15 +
      (4600938336277729005914166036113739493493656567596356478353752395177629 /
      62864273786544799804687500000000000000000000000000000000000000000000 : ℝ) * (t - (1897 / 5000
      : ℝ)) ^ 3 * ((4441 / 10000 : ℝ) - t) ^ 14 +
      (186494691833571971857038369046064848060737222801169620605660072627819377 /
      754371285438537597656250000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 / 5000
      : ℝ)) ^ 4 * ((4441 / 10000 : ℝ) - t) ^ 13 +
      (51317383258225913683369536767560710360351708723035406942829802431314183983 /
      82980841398239135742187500000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 5 * ((4441 / 10000 : ℝ) - t) ^ 12 +
      (98422741193599282273081395586227144085314181144524913936010868968042503199 /
      82980841398239135742187500000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 6 * ((4441 / 10000 : ℝ) - t) ^ 11 +
      (98529477152499859717851491452900734955249087042302622410945979466773633777 /
      55320560932159423828125000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 7 * ((4441 / 10000 : ℝ) - t) ^ 10 +
      (17053866533245143049557588289031065399837004427633794303175928598913486371 /
      8046627044677734375000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 8 * ((4441 / 10000 : ℝ) - t) ^ 9 +
      (355704371023454373965096362402684267559180622575804609186242245749016458993 /
      177025794982910156250000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 9 * ((4441 / 10000 : ℝ) - t) ^ 8 +
      (671497067797435870908166015711196174894466729017100371794436488230402665729 /
      442564487457275390625000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 10 * ((4441 / 10000 : ℝ) - t) ^ 7 +
      (802832999629017013262565106690441884932229642256467231353546307561133952869 /
      885128974914550781250000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 11 * ((4441 / 10000 : ℝ) - t) ^ 6 +
      (15156759656920549756121260688439487570240677457321418352754860911309431943 /
      35762786865234375000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 12 * ((4441 / 10000 : ℝ) - t) ^ 5 +
      (643537496734527551503416902301311075861518912679873829018898106425800148651 /
      4248619079589843750000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 13 * ((4441 / 10000 : ℝ) - t) ^ 4 +
      (169801206387869464888152736642242184963301875443944354622006532154164406029 /
      4248619079589843750000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 14 * ((4441 / 10000 : ℝ) - t) ^ 3 +
      (311502448116332579431736362615879120074437130878825293847333201631904771837 /
      42486190795898437500000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 15 * ((4441 / 10000 : ℝ) - t) ^ 2 +
      (63024824952829176984323059834215077869102173518280456742471306822042421029 /
      75531005859375000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 16 * ((4441 / 10000 : ℝ) - t) ^ 1 +
      (743999340602412887038180112865041217773258988920157783453421278915980829 /
      16784667968750000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (1897 /
      5000 : ℝ)) ^ 17 * ((4441 / 10000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      100000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf2 (t : ℝ) (h1 : (4441 / 10000 : ℝ) ≤ t) (h2 : t ≤ (9529 / 20000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (4441 / 10000 : ℝ) := by linarith
  have hb : 0 ≤ (9529 / 20000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      13107200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (743999340602412887038180112865041217773258988920157783453421278915980829 /
      16784667968750000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441 /
      10000 : ℝ)) ^ 0 * ((9529 / 20000 : ℝ) - t) ^ 17 +
      (215446047430849161181878552136623763219721528877791509120177753378350358453 /
      302124023437500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 1 * ((9529 / 20000 : ℝ) - t) ^ 16 +
      (3659712525645482112484221127104743882298712433228527257540681579352788030013 /
      679779052734375000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 2 * ((9529 / 20000 : ℝ) - t) ^ 15 +
      (6886765038267145853248778497814550434181661327264399995701637614819891159197 /
      271911621093750000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 3 * ((9529 / 20000 : ℝ) - t) ^ 14 +
      (90424254018298863388375680204841394975683921886884234755241982033463347251051 /
      1087646484375000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 4 * ((9529 / 20000 : ℝ) - t) ^ 13 +
      (732439048173845316942782742047195017035555914893564171936486252938922598665349 /
      3625488281250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 5 * ((9529 / 20000 : ℝ) - t) ^ 12 +
      (1363970750036286506525334176875913895925935018375431696717576411008253358394981 /
      3625488281250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 6 * ((9529 / 20000 : ℝ) - t) ^ 11 +
      (3975240499712074479693602103866926640110381139663241537436654600952444901454097 /
      7250976562500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (4441
      / 10000 : ℝ)) ^ 7 * ((9529 / 20000 : ℝ) - t) ^ 10 +
      (7340077179369944374626457498267522584834329901780316683713750655292084224545393 /
      11601562500000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 8 * ((9529 / 20000 :
      ℝ) - t) ^ 9 +
      (13487586765681892445574502229971754184816018179574092525196776052610889312878417 /
      23203125000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 9 * ((9529 / 20000 :
      ℝ) - t) ^ 8 +
      (24652637907061006046331248127673807998476645153738140102240516294893315654935473 /
      58007812500000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 10 * ((9529 / 20000 :
      ℝ) - t) ^ 7 +
      (85523639842695403469179214334255008217952583860066194267880162903612385519014607 /
      348046875000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 11 * ((9529 / 20000 :
      ℝ) - t) ^ 6 +
      (154414793042199741730777298933121833679321192970581611536549275344605145138761583 /
      1392187500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 12 * ((9529 / 20000 :
      ℝ) - t) ^ 5 +
      (21294016959072670801378645238716157037937141336291811055078251059332853321709579 /
      556875000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 13 * ((9529 / 20000 :
      ℝ) - t) ^ 4 + (1803518783439888944341295622849156584968897208091449109420696585157257000935231
      / 185625000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 14 * ((9529 / 20000 :
      ℝ) - t) ^ 3 + (1059904920770640428393157357957265690688790826862086424592992398006966509841013
      / 618750000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 15 * ((9529 / 20000 :
      ℝ) - t) ^ 2 + (616828478639710977740394501100735578915533194923117402559334198245385638739399
      / 3300000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 16 * ((9529 / 20000 :
      ℝ) - t) ^ 1 + (20887404078023749273656537015634579013445982294576322905303354523110299840381 /
      2200000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (4441 / 10000 : ℝ)) ^ 17 * ((9529 / 20000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      13107200000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf3 (t : ℝ) (h1 : (9529 / 20000 : ℝ) ≤ t) (h2 : t ≤ (3941 / 8000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (9529 / 20000 : ℝ) := by linarith
  have hb : 0 ≤ (3941 / 8000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      1717986918400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (20887404078023749273656537015634579013445982294576322905303354523110299840381 /
      2200000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 0 * ((3941 / 8000 :
      ℝ) - t) ^ 17 + (35674833939240212425248384748920353295021252749526229079868088100820083601809
      / 240000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 1 * ((3941 / 8000 :
      ℝ) - t) ^ 16 + (431829994699666770589739154509255888932443436393908633873546305340674636998013
      / 396000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 2 * ((3941 / 8000 :
      ℝ) - t) ^ 15 + (472964314366070754226594923011146306202601259843384424818125268489142820398731
      / 95040000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 3 * ((3941 / 8000 :
      ℝ) - t) ^ 14 +
      (3607391158949448119169649193746302973622572164155760146064081149264875331771579 /
      228096000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 4 * ((3941 / 8000 :
      ℝ) - t) ^ 13 +
      (16935390319763545383931973479749666348564968681773510949783638230059997241604083 /
      456192000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 5 * ((3941 / 8000 :
      ℝ) - t) ^ 12 +
      (6077009188601644935037594779287883772241486618931418236689609804600604605083607 /
      91238400000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 6 * ((3941 / 8000 :
      ℝ) - t) ^ 11 +
      (1134147951061842913053707911401624929351730068644197843350671478402346218649973 /
      12165120000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 7 * ((3941 / 8000 :
      ℝ) - t) ^ 10 + (400871706661098741180075512334587401674430128512709529107188796885720775330417
      / 3892838400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 8 * ((3941 / 8000 :
      ℝ) - t) ^ 9 + (140415752327206636009907908594834614405697515309860303263373050761649913816893
      / 1557135360000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (9529 / 20000 : ℝ)) ^ 9 * ((3941 / 8000 :
      ℝ) - t) ^ 8 + (48680676134839351874272388120038522101592685771007578488939182267531429619097 /
      778567680000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529
      / 20000 : ℝ)) ^ 10 * ((3941 / 8000 : ℝ) - t) ^ 7 +
      (10613924288909222559089206658415351757554761333013335565606133461335158969481 /
      311427072000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529
      / 20000 : ℝ)) ^ 11 * ((3941 / 8000 : ℝ) - t) ^ 6 +
      (3587273726305607910273467822561476612179110894897967361204240651469016031349 /
      249141657600000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529
      / 20000 : ℝ)) ^ 12 * ((3941 / 8000 : ℝ) - t) ^ 5 +
      (25034369898197603282932532874179744593496753398876154483197137509387398141 /
      5435817984000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529 /
      20000 : ℝ)) ^ 13 * ((3941 / 8000 : ℝ) - t) ^ 4 +
      (1167696240256497048112555018411261531253179023237052880515336475430080927 /
      1087163596800000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529 /
      20000 : ℝ)) ^ 14 * ((3941 / 8000 : ℝ) - t) ^ 3 +
      (372972711122787171491181160577414403853250119488308042250435084857825683 /
      2174327193600000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529 /
      20000 : ℝ)) ^ 15 * ((3941 / 8000 : ℝ) - t) ^ 2 +
      (38695060554565472881093065268409135835790668312257115236714871083516669 /
      2319282339840000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529 /
      20000 : ℝ)) ^ 16 * ((3941 / 8000 : ℝ) - t) ^ 1 +
      (229145427938719299271559477493108407322321561674429975025748809904451 /
      309237645312000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (9529 /
      20000 : ℝ)) ^ 17 * ((3941 / 8000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      1717986918400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf4 (t : ℝ) (h1 : (3941 / 8000 : ℝ) ≤ t) (h2 : t ≤ (79467 / 160000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (3941 / 8000 : ℝ) := by linarith
  have hb : 0 ≤ (79467 / 160000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 / (29514790517935282585 * 10
      ^ 69 + 600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      (229145427938719299271559477493108407322321561674429975025748809904451 /
      309237645312000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 0 * ((79467 / 160000 : ℝ) - t) ^ 17 +
      (214770299512736160809052203266894947664378654510383987684399990461141687 /
      18554258718720000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 1 * ((79467 / 160000 : ℝ) - t) ^ 16 +
      (11795404224761539814479680097065408314872799319393463959824508961489428907 /
      139156940390400000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (3941
      / 8000 : ℝ)) ^ 2 * ((79467 / 160000 : ℝ) - t) ^ 15 +
      (215031600841923429971228799638293737008229568525637602263896282642172703109 /
      556627761561600000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (3941
      / 8000 : ℝ)) ^ 3 * ((79467 / 160000 : ℝ) - t) ^ 14 +
      (9104729900547736406829638744427247422910258613996805704600766090734038615727 /
      7421703487488000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (3941
      / 8000 : ℝ)) ^ 4 * ((79467 / 160000 : ℝ) - t) ^ 13 +
      (70519976878994039653717710781679677172428749265299323582332410330140737080544621 /
      24491621508710400000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 5 * ((79467 / 160000 :
      ℝ) - t) ^ 12 +
      (115100794684083624308641942420681067605533225456034996311982039507970718291826057 /
      22265110462464000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 6 * ((79467 / 160000 :
      ℝ) - t) ^ 11 +
      (11833396505642486834116217950273910280508686136298023102976133469068818512108703059 /
      1632774767247360000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 7 * ((79467 / 160000 :
      ℝ) - t) ^ 10 +
      (69895759239211188824240108388056680894175463795423743244568710289225998731305876511 /
      8708132091985920000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 8 * ((79467 / 160000 :
      ℝ) - t) ^ 9 +
      (1228993302689273246488671532270378366410900337566830074976244196203134530427902975057 /
      174162641839718400000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t
      - (3941 / 8000 : ℝ)) ^ 9 * ((79467 / 160000 :
      ℝ) - t) ^ 8 + ((6426566046720673391355543243413932093520355 * 10 ^ 43 +
      1893866156877427146299851021271880690124477) / (130621981379788 * 10 ^ 71 +
      80000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 10 * ((79467 / 160000 : ℝ) - t) ^ 7 +
      ((21174697904516316045356437368868558116906060 * 10 ^ 44 +
      68839981082480496636954989566302520700635789) / (783731888278732 * 10 ^ 72 +
      800000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 11 * ((79467 / 160000 : ℝ) - t) ^ 6 +
      ((361350468826750604934822302108111249227607703 * 10 ^ 44 +
      12488015953968068674492688247278680958575043) / (3134927553114931 * 10 ^ 73 +
      2000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 12 * ((79467 / 160000 : ℝ) - t) ^ 5 +
      ((156081887895097148615876626476513823776329599 * 10 ^ 44 +
      75471554723049258361677089977726667263318219) / (4179903404153241 * 10 ^ 73 +
      6000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (3941 /
      8000 : ℝ)) ^ 13 * ((79467 / 160000 : ℝ) - t) ^ 4 +
      ((111013592363408498569932452382057231700109437 * 10 ^ 45 +
      585876528166927636900181940728749446628413337) / (12539710212459724 * 10 ^ 74 +
      80000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (3941
      / 8000 : ℝ)) ^ 14 * ((79467 / 160000 : ℝ) - t) ^ 3 +
      ((1810757362656964410299244504514232560117088999 * 10 ^ 45 +
      982210549433765818001604098930267453178566519) / (12539710212459724 * 10 ^ 76 +
      8000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 15 * ((79467 / 160000 :
      ℝ) - t) ^ 2 + ((9649667516688073619571231532013176853446229300 * 10 ^ 45 +
      809959480865921608181368022523345072072048851) / (66878454466451865 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 16 * ((79467 / 160000 :
      ℝ) - t) ^ 1 + ((2955961754490318933441703334706215851914686439 * 10 ^ 45 +
      874994026052012908548631772287935491907738287) / (44585636310967910 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (3941 / 8000 : ℝ)) ^ 17 * ((79467 / 160000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (29514790517935282585 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf5 (t : ℝ) (h1 : (79467 / 160000 : ℝ) ≤ t) (h2 : t ≤ (63703 / 128000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (79467 / 160000 : ℝ) := by linarith
  have hb : 0 ≤ (63703 / 128000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (507060240091291760598681282150 * 10 ^ 69 +
      400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((2955961754490318933441703334706215851914686439 * 10 ^ 45 +
      874994026052012908548631772287935491907738287) / (44585636310967910 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (79467 / 160000 : ℝ)) ^ 0 * ((63703 / 128000 :
      ℝ) - t) ^ 17 + ((1121553794122539711272419439419643010338640912 * 10 ^ 47 +
      30384857405188971903254748296591329799006457233) / (1070055271463229849 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (79467 / 160000 : ℝ)) ^ 1 * ((63703 / 128000 :
      ℝ) - t) ^ 16 + ((24964224583901646051165896551396250182211094608 * 10 ^ 46 +
      1150427236116109499613494202378127783011849791) / (3210165814389689548 * 10 ^ 76 +
      8000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (79467 / 160000 : ℝ)) ^ 2 * ((63703 / 128000 :
      ℝ) - t) ^ 15 + ((18468560133252429429790433432180815867569603846 * 10 ^ 46 +
      5365553244922187615876764891226580835642938619) / (51362653030235032780 * 10 ^ 74 +
      80000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467
      / 160000 : ℝ)) ^ 3 * ((63703 / 128000 : ℝ) - t) ^ 14 +
      ((95342643263253435683760315399224373750080594112 * 10 ^ 46 +
      9289121102414299500364894350649768253087684497) / (821802448483760524492 * 10 ^ 73 +
      8000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467
      / 160000 : ℝ)) ^ 4 * ((63703 / 128000 : ℝ) - t) ^ 13 +
      ((30366749813522617028797252129845990012842466159 * 10 ^ 47 +
      57417313981921385727110011297563322480817953883) / (1095736597978347365990 * 10 ^ 73 +
      4000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467
      / 160000 : ℝ)) ^ 5 * ((63703 / 128000 : ℝ) - t) ^ 12 +
      ((20216525096055279307392381784655931399122775844 * 10 ^ 46 +
      4422119171360269711326166735785308305834514677) / (398449671992126314905 * 10 ^ 72 +
      600000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 6 * ((63703 / 128000 : ℝ) - t) ^ 11 +
      ((25490053093676289664688785269210195893789864445 * 10 ^ 47 +
      73118653769193724143698936774928233906113186679) / (35063571135307115711692 * 10 ^ 71 +
      80000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 7 * ((63703 / 128000 : ℝ) - t) ^ 10 +
      ((18512741267045820483842399220139498965976515185 * 10 ^ 47 +
      28746478982338410206229943873657508509957774611) / (2244068552659655405548339 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 8 * ((63703 / 128000 : ℝ) - t) ^ 9 +
      ((13382002167861891810879711359147350189032237370 * 10 ^ 47 +
      23935882756898518136328695077607568541295571999) / (17952548421277243244386713 * 10 ^ 68 +
      60000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 9 * ((63703 / 128000 : ℝ) - t) ^ 8 +
      ((3207782480085178105185922431870928584165475207 * 10 ^ 47 +
      20971048587425407227329771936066776605459767497) / (5984182807092414414795571 * 10 ^ 68 +
      20000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 10 * ((63703 / 128000 : ℝ) - t) ^ 7 +
      ((11942564499996276738369807044176950346375483247 * 10 ^ 46 +
      3913972718332611080622730151736394938024439019) / (39169196555513985260480102 * 10 ^ 67 +
      4000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 11 * ((63703 / 128000 : ℝ) - t) ^ 6 +
      ((93348468234691726301718224670051721886409986319 * 10 ^ 46 +
      7958656947237812561683659233699962753481672381) / (6893778593770461405844498022 * 10 ^ 66 +
      400000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 12 * ((63703 / 128000 : ℝ) - t) ^ 5 +
      ((5067243994444938828754652081357947500862381705 * 10 ^ 46 +
      6427344274059246623939812683826032071040860533) / (110300457500327382493511968358 * 10 ^ 64 +
      4000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 / 160000
      : ℝ)) ^ 13 * ((63703 / 128000 : ℝ) - t) ^ 4 + ((168975268669581209737936653207516987615496310
      * 10 ^ 46 + 9053258836631202812144357336768363452639733157) / (147067276667103176658015957811
      * 10 ^ 63 + 200000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (79467 / 160000 : ℝ)) ^ 14 * ((63703 / 128000 :
      ℝ) - t) ^ 3 + ((391077160225134839675185790192828699947481566 * 10 ^ 45 +
      305165043979832533542866706047611654774613971) / (196089702222804235544021277081 * 10 ^ 63 +
      600000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 / 160000 :
      ℝ)) ^ 15 * ((63703 / 128000 : ℝ) - t) ^ 2 + ((896545400289941185054717053996397793427472510 *
      10 ^ 44 + 17828098981310918741225200062124844231335413) / (4183246980753157024939120577740 *
      10 ^ 62 + 80000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 /
      160000 : ℝ)) ^ 16 * ((63703 / 128000 : ℝ) - t) ^ 1 +
      ((11962995790954654692550025785952851542851802 * 10 ^ 44 +
      39835457599086323908499418238266614827366867) / (11155325282008418733170988207308 * 10 ^ 61 +
      8000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (79467 / 160000 :
      ℝ)) ^ 17 * ((63703 / 128000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (507060240091291760598681282150 * 10 ^ 69 +
      400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf6 (t : ℝ) (h1 : (63703 / 128000 : ℝ) ≤ t) (h2 : t ≤ (637677 / 1280000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (63703 / 128000 : ℝ) := by linarith
  have hb : 0 ≤ (637677 / 1280000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (66461399789245793645190353014017228 * 10 ^ 69 +
      800000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((11962995790954654692550025785952851542851802 * 10 ^ 44 +
      39835457599086323908499418238266614827366867) / (11155325282008418733170988207308 * 10 ^ 61 +
      8000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 / 128000 :
      ℝ)) ^ 0 * ((637677 / 1280000 : ℝ) - t) ^ 17 + ((556551017892054609958190151026834025657173879
      * 10 ^ 45 + 402812667375794115037154152025460966010311603) / (33465975846025256199512964621926
      * 10 ^ 62 + 40000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703
      / 128000 : ℝ)) ^ 1 * ((637677 / 1280000 : ℝ) - t) ^ 16 +
      ((151642131635256735519366224673576300720380244 * 10 ^ 47 +
      50800152918952090339937268126725057985217471331) / (12549740942259471074817361733222 * 10 ^ 63
      + 400000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 / 128000
      : ℝ)) ^ 2 * ((637677 / 1280000 : ℝ) - t) ^ 15 +
      ((41119475689946514484281527711887359641591418354 * 10 ^ 46 +
      1628377390787491817742132354801892967470560787) / (75298445653556826448904170399334 * 10 ^ 63
      + 400000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 / 128000
      : ℝ)) ^ 3 * ((637677 / 1280000 : ℝ) - t) ^ 14 +
      ((776375914909510999258799890808350048146153428885 * 10 ^ 47 +
      63145945865327634157040847354868731683665207893) / (451790673921340958693425022396006 * 10 ^
      64 + 4000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 /
      128000 : ℝ)) ^ 4 * ((637677 / 1280000 : ℝ) - t) ^ 13 +
      ((820122748416351220868919027755044763225751492130 * 10 ^ 48 +
      242642798710680901420725981770196358125890608321) / (20535939723697316304246591927091 * 10 ^
      66 + 200000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 /
      128000 : ℝ)) ^ 5 * ((637677 / 1280000 : ℝ) - t) ^ 12 +
      ((8011056463194748336835310153590299915128217967468 * 10 ^ 49 +
      4900870276762241543469614460551305424939557458729) / (112947668480335239673356255599001 * 10 ^
      67 + 6000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703 /
      128000 : ℝ)) ^ 6 * ((637677 / 1280000 : ℝ) - t) ^ 11 +
      ((3699171767536562591547867387709203021326878630510 * 10 ^ 50 +
      20931616790522383220405599302923358813704158922701) / (37649222826778413224452085199667 * 10 ^
      68 + 20000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (63703
      / 128000 : ℝ)) ^ 7 * ((637677 / 1280000 : ℝ) - t) ^ 10 +
      ((32342074552569426374847835081454228942269542437807 * 10 ^ 50 +
      19606932365824070815515898238882958256683936785759) / (301193782614227305795616681597337 * 10
      ^ 68 + 60000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 8 * ((637677 / 1280000 :
      ℝ) - t) ^ 9 + ((280140074337979985561994625884838301398690093089316 * 10 ^ 50 +
      37267366400523851049491077808908874143720667757381) / (301193782614227305795616681597337 * 10
      ^ 69 + 600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 9 * ((637677 / 1280000 :
      ℝ) - t) ^ 8 + ((240077765315959979603528961230288093917955197777934 * 10 ^ 51 +
      674031637612975392443636339972317104888376668783879) / (37649222826778413224452085199667 * 10
      ^ 71 + 20000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 10 * ((637677 / 1280000 :
      ℝ) - t) ^ 7 + ((1293322684237764305410916972477827090394602789270939 * 10 ^ 51 +
      478636909885026155874415380773755758016539438154657) / (37649222826778413224452085199667 * 10
      ^ 72 + 200000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 11 * ((637677 / 1280000 :
      ℝ) - t) ^ 6 + ((1079391398843850863281066989861186781682109197389932 * 10 ^ 52 +
      1153828485321425897435080281770980278038962433349563) / (75298445653556826448904170399334 * 10
      ^ 73 + 4000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 12 * ((637677 / 1280000 :
      ℝ) - t) ^ 5 + ((1858720958670761338271969616490390130233026670030206 * 10 ^ 51 +
      301931140391736243650540523245703910586860750998757) / (41071879447394632608493183854182 * 10
      ^ 73 + 4000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 13 * ((637677 / 1280000 :
      ℝ) - t) ^ 4 + ((213727087537460615809568818378643632863739510461792 * 10 ^ 52 +
      4053238261623435652834751434703994635674487470770209) / (20535939723697316304246591927091 * 10
      ^ 74 + 20000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (63703 / 128000 : ℝ)) ^ 14 * ((637677 / 1280000 :
      ℝ) - t) ^ 3 + ((1680854661748671962394650252389056068531874373138367 * 10 ^ 52 +
      3660337610470321997831170194569664993129261006319931) / (10267969861848658152123295963545 * 10
      ^ 76 + 6000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (63703 / 128000 : ℝ)) ^ 15 * ((637677 / 1280000 :
      ℝ) - t) ^ 2 + ((142901864647292410605493301821013203555585595196645 * 10 ^ 53 +
      20582849030494302503064148069213529611976137276810481) / (9127084321643251690776263078707 * 10
      ^ 77 + 20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) *
      (t - (63703 / 128000 : ℝ)) ^ 16 * ((637677 / 1280000 : ℝ) -
      t) ^ 1 + ((2076485896404778925862502636862796711729234034300407 * 10 ^ 51 +
      687803129886166285082476200332302106690954109740329) / (3042361440547750563592087692902 * 10 ^
      78 + 400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (63703 / 128000 : ℝ)) ^ 17 * ((637677 / 1280000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (66461399789245793645190353014017228 * 10 ^ 69 +
      800000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf7 (t : ℝ) (h1 : (637677 / 1280000 : ℝ) ≤ t) (h2 : t ≤ (510271 / 1024000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (637677 / 1280000 : ℝ) := by linarith
  have hb : 0 ≤ (510271 / 1024000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (1141798154164767904846628775559596109106197299 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((2076485896404778925862502636862796711729234034300407 * 10 ^ 51 +
      687803129886166285082476200332302106690954109740329) / (3042361440547750563592087692902 * 10 ^
      78 + 400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (637677 / 1280000 : ℝ)) ^ 0 * ((510271 / 1024000 :
      ℝ) - t) ^ 17 + ((773204077871852430978889741157999915870738167099917 * 10 ^ 53 +
      50912261563205875533077990078520348217286385043135817) / (73016674573146013526210104629657 *
      10 ^ 77 + 60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (637677 / 1280000 : ℝ)) ^ 1 * ((510271 / 1024000 : ℝ) -
      t) ^ 16 + ((50589450018948772728689883385993840062488525396149908 * 10 ^ 52 +
      2360421961836722733871926239118260912524038430913419) / (657150071158314121735890941666918 *
      10 ^ 76 + 4000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) *
      (t - (637677 / 1280000 : ℝ)) ^ 2 * ((510271 / 1024000 : ℝ) -
      t) ^ 15 + ((36604134976125829592381740530294762907828197162166370 * 10 ^ 52 +
      8725934203714368438688611072200090756591755732722537) / (10514401138533025947774255066670694 *
      10 ^ 74 + 40000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) *
      (t - (637677 / 1280000 : ℝ)) ^ 3 * ((510271 / 1024000 : ℝ) -
      t) ^ 14 + ((6830821844139283307782549426557033611803762312795618 * 10 ^ 52 +
      5740658931731707471286160165555849162447510915125791) / (6230756230241793154236595595064115 *
      10 ^ 73 + 2000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (637677 / 1280000 : ℝ)) ^ 4 * ((510271 / 1024000 :
      ℝ) - t) ^ 13 + ((188746341757259198836567202326179315964462412341504516 * 10 ^ 54 +
      961391741053934132021908551386645425693477670921511273) /
      (7402138401527250267233075566936168857 * 10 ^ 73 +
      6000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677
      / 1280000 : ℝ)) ^ 5 * ((510271 / 1024000 : ℝ) - t) ^ 12 +
      ((1342149883931635851612480812084311019498202262390464 * 10 ^ 56 +
      40010501986325276795268637434206267661050132491566410579) /
      (29608553606109001068932302267744675430 * 10 ^ 72 +
      400000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677
      / 1280000 : ℝ)) ^ 6 * ((510271 / 1024000 : ℝ) - t) ^ 11 +
      ((496346355172890134421155738487327861445531358800721699 * 10 ^ 53 +
      77123507093895040847909080475533208976806717479356447) /
      (78956142949624002850486139380652467814 * 10 ^ 71 +
      40000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 7 * ((510271 / 1024000 : ℝ) - t) ^ 10 +
      ((115870779369063420661953962759843449227850435570558115 * 10 ^ 53 +
      34733875409741901267039088300820345482281578717226327) /
      (1684397716258645394143704306787252646707 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 8 * ((510271 / 1024000 : ℝ) - t) ^ 9 +
      ((80412324635058667949242954218545997331404611081098871 * 10 ^ 53 +
      41274852139823668631119689049748556942164608795114221) /
      (13475181730069163153149634454298021173657 * 10 ^ 68 +
      60000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 9 * ((510271 / 1024000 : ℝ) - t) ^ 8 +
      ((55227606805997041962453014982882487880792461959953409 * 10 ^ 53 +
      52673082529311008487340682396568396676313831176997183) /
      (13475181730069163153149634454298021173657 * 10 ^ 68 +
      60000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 10 * ((510271 / 1024000 : ℝ) - t) ^ 7 +
      ((19514665999165388610117918947328012936338295551863888 * 10 ^ 53 +
      85707958488583934612735782622340524499484165386563827) /
      (88201189505907249729706698246314320409395 * 10 ^ 67 +
      2000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 11 * ((510271 / 1024000 : ℝ) - t) ^ 6 +
      ((143683047573880776681985651889176827867182883111619939 * 10 ^ 53 +
      63561825026484277241156307580738256329914168877893931) /
      (15523409353039675952428378891351320392053555 * 10 ^ 66 +
      200000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 12 * ((510271 / 1024000 : ℝ) - t) ^ 5 +
      ((8088668617684269531995361103830786815094066639510002 * 10 ^ 52 +
      8853440136070032603350585509190888683502013084208389) /
      (27597172183181646137650451362402347363650764 * 10 ^ 64 +
      8000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 /
      1280000 : ℝ)) ^ 13 * ((510271 / 1024000 : ℝ) - t) ^ 4 +
      ((6721462120308497833930848143181414001615571465949440 * 10 ^ 52 +
      3867574073324068765555154385129255604427398100182089) /
      (993498198594539260955416249046484505091427532 * 10 ^ 63 +
      800000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 / 1280000
      : ℝ)) ^ 14 * ((510271 / 1024000 : ℝ) - t) ^ 3 +
      ((4248228090740013937029600227922536444238061060777746 * 10 ^ 52 +
      7081131931574001593062049999413008480372150294728947) /
      (3973992794378157043821664996185938020365710131 * 10 ^ 63 +
      200000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 / 1280000
      : ℝ)) ^ 15 * ((510271 / 1024000 : ℝ) - t) ^ 2 +
      ((8717397567506972661042179482372666670993417308616761 * 10 ^ 51 +
      692335340199713067573235072296046801589441573498827) /
      (84778512946734016934862186585300011101135149465 * 10 ^ 62 +
      60000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 / 1280000
      : ℝ)) ^ 16 * ((510271 / 1024000 : ℝ) - t) ^ 1 +
      ((102048119093577716553012450103859624235584728088980 * 10 ^ 51 +
      533906022937136287999462563920688273052673715973171) /
      (226076034524624045159632497560800029603027065241 * 10 ^ 61 +
      6000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (637677 / 1280000 :
      ℝ)) ^ 17 * ((510271 / 1024000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (1141798154164767904846628775559596109106197299 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf8 (t : ℝ) (h1 : (510271 / 1024000 : ℝ) ≤ t) (h2 : t ≤ (10206067 / 20480000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (510271 / 1024000 : ℝ) := by linarith
  have hb : 0 ≤ (10206067 / 20480000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (19615942923083377386986841947523957550319860763950107852 * 10 ^ 69 +
      800000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((102048119093577716553012450103859624235584728088980 * 10 ^ 51 +
      533906022937136287999462563920688273052673715973171) /
      (226076034524624045159632497560800029603027065241 * 10 ^ 61 +
      6000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 / 1024000 :
      ℝ)) ^ 0 * ((10206067 / 20480000 : ℝ) - t) ^ 17 +
      ((9524176157428369796092215595293035421639685907898313 * 10 ^ 52 +
      3960837884049914929021828709693360935801221571797717) /
      (1356456207147744270957794985364800177618162391449 * 10 ^ 62 +
      60000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 / 1024000
      : ℝ)) ^ 1 * ((10206067 / 20480000 : ℝ) - t) ^ 16 +
      ((52076293423375877786812438882255823960098290080631460 * 10 ^ 53 +
      12660350149013724893659431528796165394213550550843827) /
      (1017342155360808203218346239023600133213621793587 * 10 ^ 63 +
      200000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 / 1024000
      : ℝ)) ^ 2 * ((10206067 / 20480000 : ℝ) - t) ^ 15 +
      ((944943407710600723917358100995887464606656181349672694 * 10 ^ 53 +
      41374506793955988996332864881687548548893719901397079) /
      (4069368621443232812873384956094400532854487174348 * 10 ^ 63 +
      800000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 / 1024000
      : ℝ)) ^ 3 * ((10206067 / 20480000 : ℝ) - t) ^ 14 +
      ((1194415597066443061651447481917453838151448646650833901 * 10 ^ 55 +
      4615947517175876022984280515298494006093959638510859181) /
      (16277474485772931251493539824377602131417948697395 * 10 ^ 64 +
      2000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 4 * ((10206067 / 20480000 : ℝ) - t) ^ 13 +
      ((92960489481319917663264277624976990432082374826957940629 * 10 ^ 55 +
      3904662569459734448171158238749957499688493389997877927) /
      (5425824828590977083831179941459200710472649565798 * 10 ^ 66 +
      400000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 5 * ((10206067 / 20480000 : ℝ) - t) ^ 12 +
      ((16597315190614848949033092132962696829160440199349084280 * 10 ^ 57 +
      504024059817684216399305815332319060046360295751364942779) /
      (5425824828590977083831179941459200710472649565798 * 10 ^ 67 +
      4000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 6 * ((10206067 / 20480000 : ℝ) - t) ^ 11 +
      ((462592787523745429257592130225568710722282906009366020779 * 10 ^ 57 +
      383091151409378104965226135942682534355496929943553746659) /
      (10851649657181954167662359882918401420945299131596 * 10 ^ 68 +
      80000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 7 * ((10206067 / 20480000 : ℝ) - t) ^ 10 +
      ((8144238107590474986267199282992295816627371899503143380814 * 10 ^ 57 +
      721185400322564176244559750983299371914849572077693593543) /
      (173626394514911266682597758126694422735124786105548 * 10 ^ 68 +
      80000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 8 * ((10206067 / 20480000 : ℝ) - t) ^ 9 +
      ((14219497744172232207317910303607361271606142051404041488038 * 10 ^ 58 +
      8234371855652641595958811217527221051139031775017538424411) /
      (347252789029822533365195516253388845470249572211097 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 9 * ((10206067 / 20480000 : ℝ) - t) ^ 8 +
      ((24593566899976732480565463219866413636114023904830345601176 * 10 ^ 59 +
      65888799893474090477997920977031339025001786529449603162847) /
      (86813197257455633341298879063347211367562393052774 * 10 ^ 71 +
      40000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271 /
      1024000 : ℝ)) ^ 10 * ((10206067 / 20480000 : ℝ) - t) ^ 7 +
      ((803371471247674505655775860211072931785906593370403509464897 * 10 ^ 59 +
      10661691392528817642067861562580809870322337626828730208909) /
      (520879183544733800047793274380083268205374358316646 * 10 ^ 72 +
      400000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271
      / 1024000 : ℝ)) ^ 11 * ((10206067 / 20480000 : ℝ) - t) ^ 6 +
      ((1357772463055351313259710190152455422142629394336057621921925 * 10 ^ 60 +
      638763510618674605956776108147091263444972507922586560386793) /
      (2083516734178935200191173097520333072821497433266585 * 10 ^ 73 +
      6000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271
      / 1024000 : ℝ)) ^ 12 * ((10206067 / 20480000 : ℝ) - t) ^ 5 +
      ((174022136277171143146305785549101030786408618189115125114357 * 10 ^ 61 +
      6018129718095169281264019479066223171503174461296011170761897) /
      (8334066936715740800764692390081332291285989733066342 * 10 ^ 73 +
      4000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (510271
      / 1024000 : ℝ)) ^ 13 * ((10206067 / 20480000 : ℝ) - t) ^ 4 +
      ((1358034190848553000511132156226114071294804515778099127941801 * 10 ^ 60 +
      982963581631484293128162414957543859067126382991663019098689) /
      (2778022312238580266921564130027110763761996577688780 * 10 ^ 74 +
      80000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (510271 / 1024000 : ℝ)) ^ 14 * ((10206067 / 20480000 :
      ℝ) - t) ^ 3 + ((7276355906870997916037812675261014459410370259775977833737071 * 10 ^ 60 +
      568090777333103121190580346816676652878237803800332097611951) /
      (926007437412860088973854710009036921253998859229593 * 10 ^ 76 +
      6000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (510271 / 1024000 : ℝ)) ^ 15 * ((10206067 / 20480000 :
      ℝ) - t) ^ 2 + ((3811612942762297183398629513114995648855921637526532134419953 * 10 ^ 61 +
      2467793973463549514736654967371290133788898125393362008083809) /
      (4938706332868587141193891786714863580021327249224499 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (510271 / 1024000 : ℝ)) ^ 16 * ((10206067 / 20480000 :
      ℝ) - t) ^ 1 + ((1144251707040548441204735081697968117959090626673057221923207 * 10 ^ 61 +
      6217192590735049726158056025066248476007581501419021803286943) /
      (3292470888579058094129261191143242386680884832816332 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (510271 / 1024000 : ℝ)) ^ 17 * ((10206067 / 20480000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (19615942923083377386986841947523957550319860763950107852 * 10 ^ 69 +
      800000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf9 (t : ℝ) (h1 : (10206067 / 20480000 : ℝ) ≤ t) (h2 : t ≤ (8164983 / 16384000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (10206067 / 20480000 : ℝ) := by linarith
  have hb : 0 ≤ (8164983 / 16384000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (336999333339382997433337688587745383420464305281757156013795128115 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((1144251707040548441204735081697968117959090626673057221923207 * 10 ^ 61 +
      6217192590735049726158056025066248476007581501419021803286943) /
      (3292470888579058094129261191143242386680884832816332 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 0 * ((8164983 / 16384000 :
      ℝ) - t) ^ 17 + ((43110385288018781767846971114136391420489935410219789780403775 * 10 ^ 61 +
      7205646233633337975114237408893511741231064070796663935298857) /
      (79019301325897394259102268587437817280341235987591987 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 1 * ((8164983 / 16384000 :
      ℝ) - t) ^ 16 + ((865763363653657961531071449685880451002321263599841347837738 * 10 ^ 62 +
      20644805768787915426141103469753807278570747233497723751880189) /
      (21550718543426562070664255069301222894638518905706905 * 10 ^ 76 +
      6000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 2 * ((8164983 / 16384000 :
      ℝ) - t) ^ 15 + ((19058676540981388135781333800623574020545967602714730975671240 * 10 ^ 61 +
      5096822974988757400566377673966122461131733349511754515405483) /
      (1034434490084474979391884243326458698942648907473931468 * 10 ^ 74 +
      80000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 3 * ((8164983 / 16384000 :
      ℝ) - t) ^ 14 + ((321833520361301300136532454473824033107199315030798416232380333 * 10 ^ 62 +
      18952420633482030981075185659245437826973625501431444834978377) /
      (546181410764602789118914880476370193041718623146235815526 * 10 ^ 73 +
      4000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 4 * ((8164983 / 16384000 :
      ℝ) - t) ^ 13 + ((276896141048705622219443771081450026471171649359848374304040016 * 10 ^ 62 +
      35196296776822202792996194431434387790608425275328058638872659) /
      (198611422096219196043241774718680070196988590234994842009 * 10 ^ 73 +
      6000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 5 * ((8164983 / 16384000 :
      ℝ) - t) ^ 12 + ((22074337322884842565918077083743098034987408315847963748740707 * 10 ^ 64 +
      2039348973340678139975184852038460947209448296644142220903255101) /
      (8738902572233644625902638087621923088667497970339773048422 * 10 ^ 72 +
      400000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (10206067 / 20480000 : ℝ)) ^ 6 * ((8164983 / 16384000 :
      ℝ) - t) ^ 11 + ((83386206514119455647823842699914135793701340007022929593666727 * 10 ^ 63 +
      607486964826847045728654652249323118381313766577621719955096359) /
      (23303740192623052335740368233658461569779994587572728129126 * 10 ^ 71 +
      40000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067
      / 20480000 : ℝ)) ^ 7 * ((8164983 / 16384000 : ℝ) - t) ^ 10 +
      ((598091353581405875433910604664030578018743866315501105232051765 * 10 ^ 62 +
      79719750982287562874874202530169801765835600956950212475454491) /
      (1491439372327875349487383566954141540465919653604654600264089 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 8 * ((8164983 / 16384000 : ℝ) - t) ^ 9 +
      ((426416826880289462459066769871707894258215683401152330179392264 * 10 ^ 62 +
      17336517489674182186970547761539119876201422720431875478172159) /
      (11931514978623002795899068535633132323727357228837236802112716 * 10 ^ 68 +
      80000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 9 * ((8164983 / 16384000 : ℝ) - t) ^ 8 +
      ((302002394616631116495583103022936487774594167415072873065700912 * 10 ^ 62 +
      38863370392293267552901245351485404822375991084773874093148691) /
      (11931514978623002795899068535633132323727357228837236802112716 * 10 ^ 68 +
      80000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 10 * ((8164983 / 16384000 : ℝ) - t) ^ 7 +
      ((135105242240168788669841262925044604611385550125989783838119692 * 10 ^ 62 +
      80431791774630631511872555982453036059133488992101660910586883) /
      (95452119828984022367192548285065058589818857830697894416901734 * 10 ^ 67 +
      4000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 11 * ((8164983 / 16384000 : ℝ) - t) ^ 6 +
      ((28543919028296386171364526686075047791537527759500807745737096 * 10 ^ 61 +
      2674986596842594876683766217130254031120490772952245188116199) /
      (46279815674658919935608508259425482952639446220944433656679628 * 10 ^ 66 +
      800000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 12 * ((8164983 / 16384000 : ℝ) - t) ^ 5 +
      ((15014689621591627473668954002677055854965134345825868977787858 * 10 ^ 62 +
      78689796792748675805893331140117668274424145871134582526379573) /
      (73307228028659729178003877082929964996980882813975982912180532019 * 10 ^ 64 +
      2000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 13 * ((8164983 / 16384000 : ℝ) - t) ^ 4 +
      ((1332838962211068356097532329164424014717562351722618210074181 * 10 ^ 61 +
      6314708850473882282046960929131349491901510148238243582898901) /
      (2665717382860353788291050075742907818072032102326399378624746618 * 10 ^ 64 +
      8800000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 14 * ((8164983 / 16384000 : ℝ) - t) ^ 3 +
      ((9002798789564030629312918546814381527131826329357087675874448 * 10 ^ 60 +
      122356275638778351263842453374431205261364798537231426419249) /
      (10662869531441415153164200302971631272288128409305597514498986475 * 10 ^ 64 +
      5200000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 15 * ((8164983 / 16384000 : ℝ) - t) ^ 2 +
      ((2200001547459498795127302969281986318081354550397024928084234 * 10 ^ 61 +
      2407646824688902171911717535004872599405788994814618567262037) /
      (25022200500449187559425323377640094718969474667170468834024288262 * 10 ^ 65 +
      55360000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 16 * ((8164983 / 16384000 : ℝ) - t) ^ 1 +
      ((28317977286944744923538681058456241178306284155562899430181 * 10 ^ 61 +
      6084139752749075857275959594924719736405025263323332386196363) /
      (66725868001197833491800862340373585917251932445787916890731435366 * 10 ^ 64 +
      8096000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (10206067 /
      20480000 : ℝ)) ^ 17 * ((8164983 / 16384000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (336999333339382997433337688587745383420464305281757156013795128115 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf10 (t : ℝ) (h1 : (8164983 / 16384000 : ℝ) ≤ t) (h2 : t ≤ (81650477 / 163840000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (8164983 / 16384000 : ℝ) := by linarith
  have hb : 0 ≤ (81650477 / 163840000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (4417117661945960823958243751857296289568709742189047395304015503231549 * 10 ^ 70 +
      4400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((28317977286944744923538681058456241178306284155562899430181 * 10 ^ 61 +
      6084139752749075857275959594924719736405025263323332386196363) /
      (66725868001197833491800862340373585917251932445787916890731435366 * 10 ^ 64 +
      8096000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 0 * ((81650477 / 163840000 : ℝ) - t) ^ 17 +
      ((12863246434674734685997879132591079229078889177417518351751993 * 10 ^ 61 +
      4736323554287422128462219977391107952221170463090801171169547) /
      (200177604003593500475402587021120757751755797337363750672194306100 * 10 ^ 65 +
      42880000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 1 * ((81650477 / 163840000 : ℝ) - t) ^ 16 +
      ((34129506971398021682289739291977414293142633730900858186906782 * 10 ^ 62 +
      99292836011356594659127014475622682082910856315007441645250779) /
      (750666015013475626782759701329202841569084240015114065020728647876 * 10 ^ 65 +
      60800000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 2 * ((81650477 / 163840000 : ℝ) - t) ^ 15 +
      ((299458099906227255508430110972148802511617817985098049517806973 * 10 ^ 62 +
      89232218149449623837295532329710934329375550642499942204070201) /
      (150133203002695125356551940265840568313816848003022813004145729575 * 10 ^ 66 +
      321600000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 3 * ((81650477 / 163840000 : ℝ) - t) ^ 14 +
      ((1822705507082635446833272840137476827423614882034382063246224210 * 10 ^ 63 +
      847740225452047816530131074617316222567910120777340505980234933) /
      (3002664060053902507131038805316811366276336960060456260082914591506 * 10 ^ 66 +
      432000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 4 * ((81650477 / 163840000 : ℝ) - t) ^ 13 +
      ((6797102142909846249498730232441060370757330233916340088075636840 * 10 ^ 64 +
      4053969441061030350872002084959778509612979531925790438807014617) /
      (5004440100089837511885064675528018943793894933434093766804857652510 * 10 ^ 67 +
      7200000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 5 * ((81650477 / 163840000 : ℝ) - t) ^ 12 +
      ((57796977281243050733930602641377174218354746782567479182478758269 * 10 ^ 64 +
      5217365993139947938322825074364553269577679097301342191993721923) /
      (25022200500449187559425323377640094718969474667170468834024288262553 * 10 ^ 67 +
      6000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 6 * ((81650477 / 163840000 : ℝ) - t) ^ 11 +
      ((76154222791169784348496372872413256132576208873418283870251944134 * 10 ^ 65 +
      71379108004904177407999045173771519017477596650858880397310977101) /
      (25022200500449187559425323377640094718969474667170468834024288262553 * 10 ^ 68 +
      60000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 7 * ((81650477 / 163840000 : ℝ) - t) ^ 10 +
      ((628028174421716486748535298412752017943342768046067833889580493176 * 10 ^ 65 +
      63059782324612265655194974738750795051601311678307322256318347519) /
      (200177604003593500475402587021120757751755797337363750672194306100428 * 10 ^ 68 +
      80000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 8 * ((81650477 / 163840000 : ℝ) - t) ^ 9 +
      ((507696136866427389914651777459739476632251927639694424871404285094 * 10 ^ 66 +
      674981313682698331209621575760335667646632989924437314751765232261) /
      (200177604003593500475402587021120757751755797337363750672194306100428 * 10 ^ 69 +
      800000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983 /
      16384000 : ℝ)) ^ 9 * ((81650477 / 163840000 : ℝ) - t) ^ 8 +
      ((4005461981629723706926129861711817641096068678072605625945634097821 * 10 ^ 66 +
      676982196576705624876395803160525523827503583060625666249815811559) /
      (25022200500449187559425323377640094718969474667170468834024288262553 * 10 ^ 71 +
      60000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983
      / 16384000 : ℝ)) ^ 10 * ((81650477 / 163840000 : ℝ) - t) ^ 7 +
      ((5852861150731584046010898525331533613161600938194674915415740413003 * 10 ^ 67 +
      8226302743549993271531709957263949367598962212706819462668666492131) /
      (75066601501347562678275970132920284156908424001511406502072864787660 * 10 ^ 72 +
      800000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t - (8164983
      / 16384000 : ℝ)) ^ 11 * ((81650477 / 163840000 : ℝ) - t) ^ 6 +
      ((43105926623769908279748417053669580252560435058431933637997641627399 * 10 ^ 67 +
      2368814274188618504755542790268793924379440963557329602111275811089) /
      (150133203002695125356551940265840568313816848003022813004145729575321 * 10 ^ 73 +
      6000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 12 * ((81650477 / 163840000 :
      ℝ) - t) ^ 5 + ((232306705673523999326399367013803267370844245338583250301571058737 * 10 ^ 69 +
      400884533554329388769420744351518128944770706384801570628615311594007) /
      (300266406005390250713103880531681136627633696006045626008291459150643 * 10 ^ 73 +
      2000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 13 * ((81650477 / 163840000 :
      ℝ) - t) ^ 4 + ((7256579735732159947431784648076271750728881627814299356332477204590 * 10 ^ 67
      + 4177196013324306183859899348172996012228817633856448436809541806873) /
      (50044401000898375118850646755280189437938949334340937668048576525107 * 10 ^ 74 +
      20000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 14 * ((81650477 / 163840000 :
      ℝ) - t) ^ 3 + ((14575964928776922112312064684278281596482467474719354972772138234476 * 10 ^ 67
      + 8334136653180736880029135904596161512151056682709155962007829520129) /
      (8340733500149729186475107792546698239656491555723489611341429420851 * 10 ^ 76 +
      2000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 15 * ((81650477 / 163840000 :
      ℝ) - t) ^ 2 + ((26787323410260593490772399974190289311332938151465639905139422572395 * 10 ^ 67
      + 2945574471329372230827971575691219153712923045873759167502419832617) /
      (22241956000399277830600287446791195305750644148595972296910478455603 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 16 * ((81650477 / 163840000 :
      ℝ) - t) ^ 1 + ((2986480216020990396403555303688605948971662396985608101010377522114 * 10 ^ 67
      + 3266639955683830186125763337142570048043880521706663433780768550273) /
      (7413985333466425943533429148930398435250214716198657432303492818534 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (8164983 / 16384000 : ℝ)) ^ 17 * ((81650477 / 163840000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (4417117661945960823958243751857296289568709742189047395304015503231549 * 10 ^ 70 +
      4400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf11 (t : ℝ) (h1 : (81650477 / 163840000 : ℝ) ≤ t) (h2 : t ≤ (20412781 / 40960000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (81650477 / 163840000 : ℝ) := by linarith
  have hb : 0 ≤ (20412781 / 40960000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (4417117661945960823958243751857296289568709742189047395304015503231549 * 10 ^ 70 +
      4400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((2986480216020990396403555303688605948971662396985608101010377522114 * 10 ^ 67 +
      3266639955683830186125763337142570048043880521706663433780768550273) /
      (7413985333466425943533429148930398435250214716198657432303492818534 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 0 * ((20412781 / 40960000 :
      ℝ) - t) ^ 17 + ((918693698288377138135966030858372842044504574446890681291607038292 * 10 ^ 68
      + 70935382691614239169137036157907488340836645688835519642653548450419) /
      (5560489000099819457650071861697798826437661037148993074227619613900 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 1 * ((20412781 / 40960000 :
      ℝ) - t) ^ 16 + ((4427723490704194683593394836401267691184472265703179154927134893388 * 10 ^ 67
      + 4945523852315818388282760231745170135775611378158907348395182804121) /
      (521295843759358074154694237034168639978530722232718100708839338803 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 2 * ((20412781 / 40960000 :
      ℝ) - t) ^ 15 + ((15878175097092744067024920103807557989436421012950022562764085945074 * 10 ^
      67 + 5595803916192541161752171130329613125785262205988133167889375417739) /
      (781943765639037111232041355551252959967796083349077151063259008204 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 3 * ((20412781 / 40960000 :
      ℝ) - t) ^ 14 + ((22490942298692296918933941061292444125519834435708575245411865316875 * 10 ^
      68 + 16421108457501793635678538307532690247919201371094755150753176756007) /
      (1172915648458555666848062033326879439951694125023615726594888512307 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 4 * ((20412781 / 40960000 :
      ℝ) - t) ^ 13 + ((143676535629908727361024981798369943898512878477661250619204994162246 * 10 ^
      68 + 98716007971731147762014512917314884402727204479219499177402367451323) /
      (146614456057319458356007754165859929993961765627951965824361064038 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 5 * ((20412781 / 40960000 :
      ℝ) - t) ^ 12 + ((54280729620193038754383950811621576717277611366679353853011709211054 * 10 ^
      67 + 6240396051572201661602357699050959082143941117473150278989133589329) /
      (1666073364287721117681906297339317386295020063953999611640466636 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 6 * ((20412781 / 40960000 :
      ℝ) - t) ^ 11 + ((13043284235320999001034121024636104274673704487439176264544098949740 * 10 ^
      67 + 2753238295901396902487622457191804489541630069826495128794955791293) /
      (169692657473749373097231196951226770826344636143462923407825305 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 7 * ((20412781 / 40960000 :
      ℝ) - t) ^ 10 + ((41158847543781183959916903188799284744710992833859326671884210429673 * 10 ^
      67 + 7734485885957528413032283658901321562864892825396785611058727884261) /
      (3054467834527488715750161545122081874874203450582332621340855500 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 8 * ((20412781 / 40960000 :
      ℝ) - t) ^ 9 + ((13745477837643145508117826752336804596885213257956564009804929333573 * 10 ^ 67
      + 4182178496409566410545469377239940645752232198255769507374877303333) /
      (763616958631872178937540386280520468718550862645583155335213875 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 9 * ((20412781 / 40960000 :
      ℝ) - t) ^ 8 + ((4426037100165478748762922404302212076668459920478123734233336120763 * 10 ^ 67
      + 4124843273831308711593901914956830017310744735642112146265048514149) /
      (23863029957246005591798137071266264647454714457674473604225433 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 10 * ((20412781 / 40960000 :
      ℝ) - t) ^ 7 + ((881591404360764463441368485074183490387119194007780656335432623635 * 10 ^ 67 +
      3068051169991993523964632963365212674990160313155314723090540982889) /
      (5965757489311501397949534267816566161863678614418618401056358 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 11 * ((20412781 / 40960000 :
      ℝ) - t) ^ 6 + ((89920223529663796340008123609231366206551678171735668320034177307 * 10 ^ 67 +
      1092463120930229679502401775461451444785659605183075766505546093539) /
      (994292914885250232991589044636094360310613102403103066842726 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 12 * ((20412781 / 40960000 :
      ℝ) - t) ^ 5 + ((169995134492767549097160231454222896238843392634062926723474074919 * 10 ^ 65 +
      35131194631777887765323863273030430837700287463438856436361043221) /
      (406756192453056913496559154623856783763432632801269436435660 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 13 * ((20412781 / 40960000 :
      ℝ) - t) ^ 4 + ((71832175338645920239979831127365012054888984861696850426502587972 * 10 ^ 64 +
      6431166466468575754670609538380525657601749111441708113345675459) /
      (50844524056632114187069894327982097970429079100158679554457 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 14 * ((20412781 / 40960000 :
      ℝ) - t) ^ 3 + ((20972120986839710653403268930062956429176052663055732149344501383 * 10 ^ 64 +
      3455188790860346531076447523433358543660601482048658692928861827) /
      (6355565507079014273383736790997762246303634887519834944307 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 15 * ((20412781 / 40960000 :
      ℝ) - t) ^ 2 + ((201836416147520689258017965098735802945799109293784840630927687 * 10 ^ 65 +
      70798264800995845973221777320948671313511705529386387634008579777) /
      (4237043671386009515589157860665174830869089925013223296204 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 16 * ((20412781 / 40960000 :
      ℝ) - t) ^ 1 + ((1131650006541673628652213195065973957577920196931830116464523 * 10 ^ 65 +
      70005545554598080622285774643931049329660361387784458187518459131) /
      (353086972615500792965763155055431235905757493751101941350 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (81650477 / 163840000 : ℝ)) ^ 17 * ((20412781 / 40960000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (4417117661945960823958243751857296289568709742189047395304015503231549 * 10 ^ 70 +
      4400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf12 (t : ℝ) (h1 : (20412781 / 40960000 : ℝ) ≤ t) (h2 : t ≤ (5103357 / 10240000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (20412781 / 40960000 : ℝ) := by linarith
  have hb : 0 ≤ (5103357 / 10240000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (2571100870814384440867139347745860164035524790052468536482201 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((1131650006541673628652213195065973957577920196931830116464523 * 10 ^ 65 +
      70005545554598080622285774643931049329660361387784458187518459131) /
      (353086972615500792965763155055431235905757493751101941350 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 0 * ((5103357 / 10240000 :
      ℝ) - t) ^ 17 + ((2168358388015152151207409991077188905914263523095795976688146395 * 10 ^ 63 +
      153962905378678177412689220367226937470112088912612545799624657) /
      (264815229461625594724322366291573426929318120313326456012 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 1 * ((5103357 / 10240000 :
      ℝ) - t) ^ 16 + ((2316755558001575107465646319822324639244854629726738696771391623 * 10 ^ 63 +
      794936943665209223594446308202306568074483992250599808173602787) /
      (24826427762027399505405221839835008774623573779374355251 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 2 * ((5103357 / 10240000 :
      ℝ) - t) ^ 15 + ((788401075488010970353836704342390178356413568177460963737155167 * 10 ^ 63 +
      216340888447862178937754238765425573618516724767402983112307539) /
      (12413213881013699752702610919917504387311786889687177625 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 3 * ((5103357 / 10240000 :
      ℝ) - t) ^ 14 + ((201095353722214944213212119717167511142049410922823525056871499 * 10 ^ 63 +
      324214981928548161221114947434843558658239087533559227960835309) /
      (689622993389649986261256162217639132628432604982620979 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 4 * ((5103357 / 10240000 :
      ℝ) - t) ^ 13 + ((8236982581808456691950187633960327060076978383055241455717822114 * 10 ^ 64 +
      2647400102142743175651569163086334033139381009156727827337235051) /
      (8534084543196918579983045007443284266276853486659934617 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 5 * ((5103357 / 10240000 :
      ℝ) - t) ^ 12 + ((2558164678848832803969448295723045230224427494131502061071778652 * 10 ^ 64 +
      7037109693732582981521807519717676568206746915219044159289875547) /
      (1066760567899614822497880625930410533284606685832491827 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 6 * ((5103357 / 10240000 :
      ℝ) - t) ^ 11 + ((4078275262790615508016772014614621298251610446130754566440890725 * 10 ^ 63 +
      591227653622198470318218730159431623933271436146398978205944469) /
      (88896713991634568541490052160867544440383890486040985 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 7 * ((5103357 / 10240000 :
      ℝ) - t) ^ 10 + ((406793850787036586384022935839308804024629116140526947567846213 * 10 ^ 63 +
      547066457758362213838171689800712634174905903917993025768216631) /
      (59264475994423045694326701440578362960255926990693990 * 10 ^ 77 +
      40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 8 * ((5103357 / 10240000 :
      ℝ) - t) ^ 9 + ((11999442252553025600142726300236532196652194467408390024811752 * 10 ^ 64 +
      2098636996428032826159370350716447074219503378007852963110136807) /
      (14816118998605761423581675360144590740063981747673497 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 9 * ((5103357 / 10240000 :
      ℝ) - t) ^ 8 + ((10488899005921739914880556481313991841102364844283144242316771 * 10 ^ 64 +
      2006368693920351849022841706107712886659191388729609999457258437) /
      (1389011156119290133460782065013555381880998288844390 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 10 * ((5103357 / 10240000 :
      ℝ) - t) ^ 7 + ((577277571730313988787010340528992519269050130927396894396012475 * 10 ^ 62 +
      20230119630753885450393435052715116153318603341465298702541579) /
      (1041758367089467600095586548760166536410748716633292 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 11 * ((5103357 / 10240000 :
      ℝ) - t) ^ 6 + ((1498951625328335364255982599644017213564487819747040166854448 * 10 ^ 63 +
      708327691663466261469736528112628834566796227044341858722753233) /
      (47352653049521254549799388580007569836852214392422 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 12 * ((5103357 / 10240000 :
      ℝ) - t) ^ 5 + ((3992468559475249651771474034650856496730437461434165527358901 * 10 ^ 61 +
      7640217166330046830388858425596692912610446465183576339753183) /
      (28937732419151877780432959687782403789187464350924 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 13 * ((5103357 / 10240000 :
      ℝ) - t) ^ 4 + ((1443736109078181871122863951678056799240898191971151117291905 * 10 ^ 61 +
      1784214910031662802184097962499087422304267761853273583083137) /
      (32554948971545862502987079648755204262835897394790 * 10 ^ 77 +
      40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 14 * ((5103357 / 10240000 :
      ℝ) - t) ^ 3 + ((4034444722508373190478797083688853223764474170720760894208984 * 10 ^ 60 +
      718236177724700460124034380024398266720898198977710473361489) /
      (4069368621443232812873384956094400532854487174348 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 15 * ((5103357 / 10240000 :
      ℝ) - t) ^ 2 + ((373628968081811409578096450430132995831943849213333093981895 * 10 ^ 60 +
      420119596464587646715083800059559723997470508332325351737611) /
      (2712912414295488541915589970729600355236324782899 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 16 * ((5103357 / 10240000 :
      ℝ) - t) ^ 1 + ((20247751469784885840580223500139644861682514581738565516577 * 10 ^ 59 +
      33480691896721720191176692938275647786832207463769277909017) /
      (226076034524624045159632497560800029603027065241 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (20412781 / 40960000 : ℝ)) ^ 17 * ((5103357 / 10240000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (2571100870814384440867139347745860164035524790052468536482201 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf13 (t : ℝ) (h1 : (5103357 / 10240000 : ℝ) ≤ t) (h2 : t ≤ (1276001 / 2560000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (5103357 / 10240000 : ℝ) := by linarith
  have hb : 0 ≤ (1276001 / 2560000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (149657767662684458824057326870147381212767492400742 * 10 ^ 69 +
      400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((20247751469784885840580223500139644861682514581738565516577 * 10 ^ 59 +
      33480691896721720191176692938275647786832207463769277909017) /
      (226076034524624045159632497560800029603027065241 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 0 * ((1276001 / 2560000 :
      ℝ) - t) ^ 17 + ((356721735994257948391748122058569870352400681552500816727066 * 10 ^ 59 +
      54364209299862750508743224800182615411185598732210128765431) /
      (169557025893468033869724373170600022202270298931 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 1 * ((1276001 / 2560000 :
      ℝ) - t) ^ 16 + ((356462885779218585723649412242673442749825326147355865526845 * 10 ^ 59 +
      42393424296728174370148179196372458214373531120339870201449) /
      (15895971177512628175286659984743752081462840524 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 2 * ((1276001 / 2560000 :
      ℝ) - t) ^ 15 + ((10463304181815428423171773235644561077252467410155719385559 * 10 ^ 59 +
      69148652096746480461700021546857546310006120159980993446487) /
      (722544144432392189785757272033806912793765478 * 10 ^ 77 +
      40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 3 * ((1276001 / 2560000 :
      ℝ) - t) ^ 14 + ((25344825885998806539008006510915907869697988677304744644770 * 10 ^ 60 +
      705086832786735448275316582183596923770344429784898787340007) /
      (3973992794378157043821664996185938020365710131 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 4 * ((1276001 / 2560000 :
      ℝ) - t) ^ 13 + ((33804564405031245018687530024127458434309050664035309632549 * 10 ^ 60 +
      409653280031531585714045752613150052438614961799528971042621) /
      (165583033099089876825902708174414084181904588 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 5 * ((1276001 / 2560000 :
      ℝ) - t) ^ 12 + ((102158573895154312162806082650924116413053158694523299882760 * 10 ^ 59 +
      53318497650100945820309779644873973461912523475692315125153) /
      (20697879137386234603237838521801760522738073 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 6 * ((1276001 / 2560000 :
      ℝ) - t) ^ 11 + ((4776510525720116975378077583955739363759584611818613031664 * 10 ^ 60 +
      200340540640905021090432631129816653815620249899958201214817) /
      (5174469784346558650809459630450440130684518 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 7 * ((1276001 / 2560000 :
      ℝ) - t) ^ 10 + ((14023780284596486157894388923453244780177237213205085576223 * 10 ^ 59 +
      85540590881751378555352402546106024019179951007964963605781) /
      (10348939568693117301618919260900880261369036 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 8 * ((1276001 / 2560000 :
      ℝ) - t) ^ 9 + ((40702402112796177390722223830073533873583886484494425522492 * 10 ^ 58 +
      2789169222624013537477584808193834842484678863393208243033) /
      (2587234892173279325404729815225220065342259 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 9 * ((1276001 / 2560000 :
      ℝ) - t) ^ 8 + ((4331674899635176110604921721922649575477526984019130766604 * 10 ^ 57 +
      781664573396443705193038002101070439746738400753567969047) /
      (2994484828904258478477696545399560260812 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 10 * ((1276001 / 2560000 :
      ℝ) - t) ^ 7 + ((6359486682132457860938676328281847545094107355354864710077 * 10 ^ 58 +
      2455266864613241917272493729785381550269029971818624443087) /
      (60638317785311234189173355044341095281459 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 11 * ((1276001 / 2560000 :
      ℝ) - t) ^ 6 + ((179728513264967432345992301106209606525456396987717454783 * 10 ^ 59 +
      20576444446104795510163287959988258716948113812509727452891) /
      (30319158892655617094586677522170547640729 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 12 * ((1276001 / 2560000 :
      ℝ) - t) ^ 5 + ((388025027820155795405815807881160131710130349010378298553 * 10 ^ 57 +
      720726000005369542943945332310036549050888882334429515251) /
      (15159579446327808547293338761085273820364 * 10 ^ 77 +
      80000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 13 * ((1276001 / 2560000 :
      ℝ) - t) ^ 4 + ((19088387067479956017902265825639757913590571878372870511 * 10 ^ 55 +
      9660822616966707054958608300062174451169961085646485929) /
      (23394412725814519363107004260934064537 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 14 * ((1276001 / 2560000 :
      ℝ) - t) ^ 3 + ((47651863189004295043191573884150190673090246851574499913 * 10 ^ 55 +
      6296283366376749294204005630617603415567852248446399973) /
      (26318714316541334283495379793550822604 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 15 * ((1276001 / 2560000 :
      ℝ) - t) ^ 2 + ((4383629023268868446046157278737191169218758607672583197 * 10 ^ 55 +
      7570501059219411901477571032630731766416501465324118563) /
      (17545809544360889522330253195700548403 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 16 * ((1276001 / 2560000 :
      ℝ) - t) ^ 1 + ((236127251556112326207852740918979182583768015905587853 * 10 ^ 54 +
      321651046573852214846566983836370133537388054004135109) /
      (1462150795363407460194187766308379033 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (5103357 / 10240000 : ℝ)) ^ 17 * ((1276001 / 2560000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (149657767662684458824057326870147381212767492400742 * 10 ^ 69 +
      400000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf14 (t : ℝ) (h1 : (1276001 / 2560000 : ℝ) ≤ t) (h2 : t ≤ (159581 / 320000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (1276001 / 2560000 : ℝ) := by linarith
  have hb : 0 ≤ (159581 / 320000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      (8711228593176024664662389950253266213273 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((236127251556112326207852740918979182583768015905587853 * 10 ^ 54 +
      321651046573852214846566983836370133537388054004135109) /
      (1462150795363407460194187766308379033 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 0 * ((159581 / 320000 :
      ℝ) - t) ^ 17 + ((2047019864264994840317609518370972483334157247399883827 * 10 ^ 54 +
      431314477139112860549626230705456535702181538216291779) /
      (548306548261277797572820412365642137 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 1 * ((159581 / 320000 :
      ℝ) - t) ^ 16 + ((917850314083978186975927403912498996423118566091528107 * 10 ^ 53 +
      45023444225538514258516459979845754550542776782016527) / (2336533586340672432838723348149043 *
      10 ^ 78 + 200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (1276001 / 2560000 : ℝ)) ^ 2 * ((159581 / 320000 : ℝ) -
      t) ^ 15 + ((48883182962323893222574544999850334347030063691804060 * 10 ^ 53 +
      60056248481504900984053781562936117284080364410927729) / (194711132195056036069893612345753 *
      10 ^ 77 + 60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (1276001 / 2560000 : ℝ)) ^ 3 * ((159581 / 320000 : ℝ) -
      t) ^ 14 + ((1585129353786176328641802483626504170495210460771417555 * 10 ^ 54 +
      902355698969654418114670674943726038291626779041504371) / (14457301565482910678189600716672204
      * 10 ^ 77 + 80000000000000000000000000000000000000000000000000000000000000000000000000000) :
      ℝ) * (t - (1276001 / 2560000 : ℝ)) ^ 4 * ((159581 / 320000 :
      ℝ) - t) ^ 13 + ((286326196021863270117364153837584352849056984358972600 * 10 ^ 54 +
      580095658367370209819925317183718074192875721191034833) / (82143758894789265216986367708364 *
      10 ^ 78 + 800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (1276001 / 2560000 : ℝ)) ^ 5 * ((159581 / 320000 : ℝ) -
      t) ^ 12 + ((473200678681178903490133412257856497485272964552181005 * 10 ^ 54 +
      171843198737725245944593161106541856042350670073506703) / (56473834240167619836678127799500 *
      10 ^ 78 + 800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (1276001 / 2560000 : ℝ)) ^ 6 * ((159581 / 320000 : ℝ) -
      t) ^ 11 + ((36698684894799163888383200188787726378976419854533701 * 10 ^ 54 +
      609281854939261196508548552370943465893417310470425613) / (2353076426673650826528255324979 *
      10 ^ 78 + 200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ)
      * (t - (1276001 / 2560000 : ℝ)) ^ 7 * ((159581 / 320000 : ℝ) -
      t) ^ 10 + ((53655006874056498641593010479918766775730345538124668 * 10 ^ 53 +
      91784060910087134128764996874333266813840795674520153) / (2353076426673650826528255324979 * 10
      ^ 77 + 20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) *
      (t - (1276001 / 2560000 : ℝ)) ^ 8 * ((159581 / 320000 : ℝ) -
      t) ^ 9 + ((77593038288197198418233704348751116757311605705272992 * 10 ^ 52 +
      4125196829030624225116481992370738186448968169067893) / (294134553334206353316031915622 * 10 ^
      77 + 40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (1276001 / 2560000 : ℝ)) ^ 9 * ((159581 / 320000 :
      ℝ) - t) ^ 8 + ((11114356812258941526701658551376220720619984149732506 * 10 ^ 52 +
      9838310787162340380375479627141803829716974336524833) / (4595852395846974270562998681 * 10 ^
      78 + 600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t
      - (1276001 / 2560000 : ℝ)) ^ 10 * ((159581 / 320000 :
      ℝ) - t) ^ 7 + ((1004604677446637371268195258982015687230734623460284 * 10 ^ 52 +
      1242364767471811485933151564724032407607736532980801) / (574481549480871783820374835 * 10 ^ 78
      + 200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 11 * ((159581 / 320000 :
      ℝ) - t) ^ 6 + ((128755592267875303194278577302290642375204866109610 * 10 ^ 51 +
      990439097665240384232241366638460418611330097731671) / (13056398851837995086826700 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 12 * ((159581 / 320000 :
      ℝ) - t) ^ 5 + ((457728373131333061673950501604780890984761101073772 * 10 ^ 50 +
      37743220685949445169990661508709966081903680704391) / (107715290527663459466320281 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 13 * ((159581 / 320000 :
      ℝ) - t) ^ 4 + ((8275476243181291646603541804610326786305683408440 * 10 ^ 49 +
      5833697918974387572065835496812039501180296691223) / (612018696179906019695001 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 14 * ((159581 / 320000 :
      ℝ) - t) ^ 3 + ((1145851133254965213908964625911150681213369670673 * 10 ^ 49 +
      1280021466103218386030616585803687068643919669563) / (38251168511244126230937 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 15 * ((159581 / 320000 :
      ℝ) - t) ^ 2 + ((1929711770352318523464633525315311868542991985939 * 10 ^ 48 +
      216663981471426738804492613229227245139360906237) / (46751428180409487615590 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 16 * ((159581 / 320000 :
      ℝ) - t) ^ 1 + ((17301529989179249636350197480622218007450643553 * 10 ^ 47 +
      52269744723821832915972833297703933253843822449) / (649325391394576216883 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (1276001 / 2560000 : ℝ)) ^ 17 * ((159581 / 320000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (8711228593176024664662389950253266213273 * 10 ^ 69 +
      600000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf15 (t : ℝ) (h1 : (159581 / 320000 : ℝ) ≤ t) (h2 : t ≤ (40057 / 80000 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (159581 / 320000 : ℝ) := by linarith
  have hb : 0 ≤ (40057 / 80000 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 / (3868562622766813359059763
      * 10 ^ 69 + 200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) =
      ((17301529989179249636350197480622218007450643553 * 10 ^ 47 +
      52269744723821832915972833297703933253843822449) / (649325391394576216883 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 0 * ((40057 / 80000 :
      ℝ) - t) ^ 17 + ((113177227289416037865197166941591887770740407845 * 10 ^ 48 +
      214693625807809296622524709427272211350895651509) / (1460982130637796487987 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 1 * ((40057 / 80000 :
      ℝ) - t) ^ 16 + ((40039955632994808735466721179763032620051281592 * 10 ^ 49 +
      6068199274355003031804430414169334211030317128057) / (410901224241880262246 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 2 * ((40057 / 80000 :
      ℝ) - t) ^ 15 + ((146570509680646302917415614702169017404366574187 * 10 ^ 48 +
      408534784283895642698449345632422965004443699429) / (205450612120940131123 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 3 * ((40057 / 80000 :
      ℝ) - t) ^ 14 + ((355435854657137012564777492920376814902203962655 * 10 ^ 48 +
      146298721054563680274223103204993327761470516391) / (102725306060470065561 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 4 * ((40057 / 80000 :
      ℝ) - t) ^ 13 + ((51138052641785523423566333754683484857651627306 * 10 ^ 49 +
      6024748398305446821854920751870449841341500149717) / (4280221085852919398 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 5 * ((40057 / 80000 :
      ℝ) - t) ^ 12 + ((164227372523681197230315968281625548440959364399 * 10 ^ 48 +
      841228307834911307334606511654719585757554402449) / (535027635731614924 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 6 * ((40057 / 80000 :
      ℝ) - t) ^ 11 + ((807030414996756923436803345503783996402222949906 * 10 ^ 47 +
      69707931939846582349319957533749260152921013769) / (133756908932903731 * 10 ^ 78 +
      200000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 7 * ((40057 / 80000 :
      ℝ) - t) ^ 10 + ((246965849724746608781209769311692276356641402573 * 10 ^ 47 +
      82846820507740662222214249083680444780154019893) / (267513817865807462 * 10 ^ 77 +
      40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 8 * ((40057 / 80000 :
      ℝ) - t) ^ 9 + ((74233646312155739131872455150681789333516079055 * 10 ^ 47 +
      92034385060971621228866436890534627655836516721) / (66878454466451865 * 10 ^ 77 +
      60000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 9 * ((40057 / 80000 :
      ℝ) - t) ^ 8 + ((19981758238247105404244095438153552990724378736 * 10 ^ 46 +
      7552203891163835477274815409970840208372130967) / (189995609279692 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 10 * ((40057 / 80000 :
      ℝ) - t) ^ 7 + ((12266329445573391159887392693693322456990084022 * 10 ^ 47 +
      35985269298016273546900161534033564829480132679) / (1567463776557465 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 11 * ((40057 / 80000 :
      ℝ) - t) ^ 6 + ((35463989916491824545568939006715975369927260379 * 10 ^ 46 +
      2722602582984588311666566538200003567295731163) / (783731888278732 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 12 * ((40057 / 80000 :
      ℝ) - t) ^ 5 + ((7811863764779361193607986421881775474479253061 * 10 ^ 45 +
      536162337399592631411751907576266203255429147) / (391865944139366 * 10 ^ 77 +
      40000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 13 * ((40057 / 80000 :
      ℝ) - t) ^ 4 + ((32009702583676617629926443189188126469391771 * 10 ^ 44 +
      56176521244991387383048577741737083237266563) / (494780232499 * 10 ^ 77 +
      20000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 14 * ((40057 / 80000 :
      ℝ) - t) ^ 3 + ((99244985268392120441358507378220070079674960 * 10 ^ 44 +
      17748334795047630981265536199522537546819821) / (680322819686 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 15 * ((40057 / 80000 :
      ℝ) - t) ^ 2 + ((92629779507593472156911660021139069205286800 * 10 ^ 43 +
      6438289244218324861325109866761887506803779) / (453548546457 * 10 ^ 78 +
      600000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 16 * ((40057 / 80000 :
      ℝ) - t) ^ 1 +
      (5055601063675217580732817140383641529333741974720189156342809806956509169389223137213 /
      (37795712204 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (159581 / 320000 : ℝ)) ^ 17 * ((40057 / 80000 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      (3868562622766813359059763 * 10 ^ 69 +
      200000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_leaf16 (t : ℝ) (h1 : (40057 / 80000 : ℝ) ≤ t) (h2 : t ≤ (318 / 625 :
    ℝ)) : 0 ≤ topPB3 t := by
  have ha : 0 ≤ t - (40057 / 80000 : ℝ) := by linarith
  have hb : 0 ≤ (318 / 625 : ℝ) - t := by linarith
  have e : topPB3 t * (610060310396930089845734850160855603277370906887 /
      225179981368524800000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (5055601063675217580732817140383641529333741974720189156342809806956509169389223137213 /
      (37795712204 * 10 ^ 78 +
      800000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (40057 / 80000 : ℝ)) ^ 0 * ((318 / 625 :
      ℝ) - t) ^ 17 +
      (1417501860004866255928717853853273038778266394981871057223014216596874888407673410881 /
      (442918502 * 10 ^ 78 +
      400000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) * (t -
      (40057 / 80000 : ℝ)) ^ 1 * ((318 / 625 :
      ℝ) - t) ^ 16 +
      (179838713759628618574875279961879284189821640369187132752579669570420870310020854803 /
      5190451200000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) *
      (t - (40057 / 80000 : ℝ)) ^ 2 * ((318 / 625 : ℝ) -
      t) ^ 15 + (919423823951304029265673790692045469185831721397316883441136963530638540684867411 /
      4055040000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (40057 / 80000 : ℝ)) ^ 3 * ((318 / 625 :
      ℝ) - t) ^ 14 +
      (36864777979059386315219920684642422790296136185633579523585250587110283596302055473 /
      36495360000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t
      - (40057 / 80000 : ℝ)) ^ 4 * ((318 / 625 :
      ℝ) - t) ^ 13 +
      (2328354662875889095663156838279717521944358037691001663444460030330688137439233863 /
      712800000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (40057 / 80000 : ℝ)) ^ 5 * ((318 / 625 :
      ℝ) - t) ^ 12 +
      (32276646968032137637486777251496234786214571930358845661085908391851175178444347 /
      4050000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t -
      (40057 / 80000 : ℝ)) ^ 6 * ((318 / 625 :
      ℝ) - t) ^ 11 + (2476789084115218140524930072480386147537755385852530183086959476378329917607 /
      164794921875000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (40057
      / 80000 : ℝ)) ^ 7 * ((318 / 625 : ℝ) - t) ^ 10 +
      (16121665377490677426019072313338700739421613252446565426564114283516989200547 /
      725097656250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t - (40057
      / 80000 : ℝ)) ^ 8 * ((318 / 625 : ℝ) - t) ^ 9 +
      (4602482272881780858897014842126085868522476112619485547811985301408326479 /
      177025794982910156250000000000000000000000000000000000000000000000000000 : ℝ) * (t - (40057 /
      80000 : ℝ)) ^ 9 * ((318 / 625 : ℝ) - t) ^ 8 +
      (5326036727580146512049658340169957693468184442208284425441235945575259813 /
      221282243728637695312500000000000000000000000000000000000000000000000000 : ℝ) * (t - (40057 /
      80000 : ℝ)) ^ 10 * ((318 / 625 : ℝ) - t) ^ 7 +
      (3795378081557282061742574660097478074715745811637815491203398240608593 /
      216095941141247749328613281250000000000000000000000000000000000000000 : ℝ) * (t - (40057 /
      80000 : ℝ)) ^ 11 * ((318 / 625 : ℝ) - t) ^ 6 +
      (2158597163861217048241900925072097754951343834112213331919054522031673 /
      216095941141247749328613281250000000000000000000000000000000000000000 : ℝ) * (t - (40057 /
      80000 : ℝ)) ^ 12 * ((318 / 625 : ℝ) - t) ^ 5 +
      (2197600273519955331599451329634259954616034020815362003789481320581 /
      506474862049799412488937377929687500000000000000000000000000000000 : ℝ) * (t - (40057 / 80000
      : ℝ)) ^ 13 * ((318 / 625 : ℝ) - t) ^ 4 +
      (88075097769012974416959049100475287806675853703870719698714709719 /
      63309357756224926561117172241210937500000000000000000000000000000 : ℝ) * (t - (40057 / 80000 :
      ℝ)) ^ 14 * ((318 / 625 : ℝ) - t) ^ 3 +
      (47983342403486796388128345831966486152343270357558255726779791 /
      154563861709533512112102471292018890380859375000000000000000000 : ℝ) * (t - (40057 / 80000 :
      ℝ)) ^ 15 * ((318 / 625 : ℝ) - t) ^ 2 +
      (277397741183207818361051984470908943391315302386593735945681 /
      6440160904563896338004269637167453765869140625000000000000000 : ℝ) * (t - (40057 / 80000 :
      ℝ)) ^ 16 * ((318 / 625 : ℝ) - t) ^ 1 +
      (751123415792368864517103561340340238139285518894090413779 /
      268340037690162347416844568215310573577880859375000000000000 : ℝ) * (t - (40057 / 80000 :
      ℝ)) ^ 17 * ((318 / 625 : ℝ) - t) ^ 0 := by
    unfold topPB3; ring
  have hpos : 0 ≤ topPB3 t * (610060310396930089845734850160855603277370906887 /
      225179981368524800000000000000000000000000000000000000000000000000000000000000000000 : ℝ) :=
      by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0))
        (pow_nonneg hb 17)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb
        16))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 15)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb
        14))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 13)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb
        12))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 11)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb
        10))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 9)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb
        8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 10)) (pow_nonneg hb 7)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 11)) (pow_nonneg hb
        6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 12)) (pow_nonneg hb 5)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 13)) (pow_nonneg hb
        4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 14)) (pow_nonneg hb 3)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 15)) (pow_nonneg hb
        2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 16)) (pow_nonneg hb 1)))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 17)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem topPB3_nonneg (t : ℝ) (h1 : (1 / 4 : ℝ) ≤ t) (h2 : t ≤ (318 / 625 : ℝ)) : 0 ≤ topPB3 t := by
  by_cases c0 : t ≤ (1897 / 5000 : ℝ)
  · exact topPB3_leaf0 t h1 c0
  by_cases c1 : t ≤ (4441 / 10000 : ℝ)
  · exact topPB3_leaf1 t (not_le.mp c0).le c1
  by_cases c2 : t ≤ (9529 / 20000 : ℝ)
  · exact topPB3_leaf2 t (not_le.mp c1).le c2
  by_cases c3 : t ≤ (3941 / 8000 : ℝ)
  · exact topPB3_leaf3 t (not_le.mp c2).le c3
  by_cases c4 : t ≤ (79467 / 160000 : ℝ)
  · exact topPB3_leaf4 t (not_le.mp c3).le c4
  by_cases c5 : t ≤ (63703 / 128000 : ℝ)
  · exact topPB3_leaf5 t (not_le.mp c4).le c5
  by_cases c6 : t ≤ (637677 / 1280000 : ℝ)
  · exact topPB3_leaf6 t (not_le.mp c5).le c6
  by_cases c7 : t ≤ (510271 / 1024000 : ℝ)
  · exact topPB3_leaf7 t (not_le.mp c6).le c7
  by_cases c8 : t ≤ (10206067 / 20480000 : ℝ)
  · exact topPB3_leaf8 t (not_le.mp c7).le c8
  by_cases c9 : t ≤ (8164983 / 16384000 : ℝ)
  · exact topPB3_leaf9 t (not_le.mp c8).le c9
  by_cases c10 : t ≤ (81650477 / 163840000 : ℝ)
  · exact topPB3_leaf10 t (not_le.mp c9).le c10
  by_cases c11 : t ≤ (20412781 / 40960000 : ℝ)
  · exact topPB3_leaf11 t (not_le.mp c10).le c11
  by_cases c12 : t ≤ (5103357 / 10240000 : ℝ)
  · exact topPB3_leaf12 t (not_le.mp c11).le c12
  by_cases c13 : t ≤ (1276001 / 2560000 : ℝ)
  · exact topPB3_leaf13 t (not_le.mp c12).le c13
  by_cases c14 : t ≤ (159581 / 320000 : ℝ)
  · exact topPB3_leaf14 t (not_le.mp c13).le c14
  by_cases c15 : t ≤ (40057 / 80000 : ℝ)
  · exact topPB3_leaf15 t (not_le.mp c14).le c15
  exact topPB3_leaf16 t (not_le.mp c15).le h2

end

end D4Packing.Bridge
