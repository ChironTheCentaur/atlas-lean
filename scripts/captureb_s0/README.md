# captureB S0 kernel checks (Jaswal D4, class B rows B1-B3)

Generator and restart-proof driver for the dense part `S0 = Σ_j q_j²` of the captureB orbit certificate.
The Lean side is `MathlibExt/Geometry/SpherePackingDimensionFour/Capture/OrbitS0.lean`; its theorem
`reyn_sqS_of` turns three kernel checks into the Reynolds sum

    Σ_{k<1152} sqS (qv qT) (famW k z) = Σ_o (vp_o − vn_o) · orbE (rep_o) z

* `pieceOK memAll 0 2^28 3921225` — every orbit group routes (each member is the sorted image of its rep under
  a stored element, with the stored sign), codes strictly increase, every rep is the minimum of its 1152 images,
  reps strictly increase, 3,921,225 members in all (so the groups partition the degree-≤4 monomials);
* `leavesK qT<row> 4753` — the packed q table is well formed;
* `gokZ qT<row> memAll val<row>All` — each orbit value equals the signed sum of its members' coefficients.

The generated modules (1,337 files, 69 MB, `Capture/S0/`, gitignored) are written by `gen_s0.py` from
`OrbitGroup.lean` and `qy_<row>.json` (the 17 generators of each row in the `y` coordinates, exact integers, made
from the cert npz `gen_mid_t-*.npz` by r7c `s0.gen_y`; B1 = t 0.49-0.6084, B2 = 0.6084-0.7225, B3 = 0.7225-0.75).
`MANIFEST.sha256` pins every generated file; `drive.py gen` refuses a mismatch. The generator is untrusted: every
claim is re-checked by the kernel.

    python3 scripts/captureb_s0/drive.py gen              # needs numpy; ~1 min
    python3 scripts/captureb_s0/drive.py run [--jobs N]   # resumable; rerun after any restart
    python3 scripts/captureb_s0/drive.py status

Measured on a 4-core / 15 GB cloud container (Lean 4.36, one module at a time): QT<row> 12 min / 4 GB;
Mem<i> 25 s / 3.3 GB; Route<i> 60-75 s / up to 10.3 GB; Val<row>_<i> 45-60 s / up to 9.4 GB; Route and Sum<row>
10 s. 266 pieces => about 1 h QT + 2 h Mem + 5 h Route + 3 x 4 h Val ≈ 20 h serial.

Controls (12-23): a flipped sign bit in one member turns `Route100` red; a value +1 turns `ValB1_100` red; both
restored green. `gen_s0.py --plant-route K --plant-val ROW:K` reproduces the plants.
