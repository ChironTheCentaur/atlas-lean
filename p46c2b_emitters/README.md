# P46-C2b-7 Portable Multi-Core Emitter & GCP Runner Bundle

Self-contained, **zero-pip-dependency** (Python 3.10+ stdlib only) bundle for parallel
pure-kernel Lean 4 certificate emission and verification for the 3D Ising Closed 2D Island
capstone (`feat/p46c2b-capstone-island`, stacked on `#336`).

## Contents

- `gcp_parallel_bundle.py` — Multi-core (`ProcessPoolExecutor`) mixed-box emitter with
  automatic recursive bisection (`de`/`ds`), resumable tile caching, and built-in
  <=100-char / zero-forbidden-token / copyright / import auditing.
- `gcp_run_all.sh` — Turnkey Ubuntu 24.04 GCP VM script: clones repo, emits all 4
  non-overlapping mixed-box groups (`botb`, `m5`, `m7`, `m8`), pushes
  `staging/p46c2b-gcp-{botb,m5,m7,m8}`, warms Mathlib cache, and runs parallel
  pure-kernel `lake build` on unclaimed staging batches (`batch2b`, `batch3a`, optional
  `batch3b`, plus `gcp-*`), pushing `verified/p46c2b-<batch>` for each 0-error,
  0-warning batch.
- `emit_split_modules.py`, `emit_bi_q2_lean.py`, `emit_fast_cert.py`, `emit_c3_cert.py`,
  `emit_l15_fast_cert.py`, `test_all_centered_l15.py`, `verify_bi_q2_l15.py`,
  `p46c1_phase_a.py`, `check_coverage.py` — Portable stdlib-only core emitters.
- `plans/eq{7,9,11,15}_s{20,25,35}.pkl` — Precomputed outward-rounded equal-external
  Casimir PDE tables (`eq7_s20`, `eq9_s20`, `eq9_s25`, `eq9_s35`, `eq11_s25`, `eq11_s35`,
  `eq15_s35`).

## Non-Overlapping GCP Manifest (ZERO Overlap with PC / 2-Core VM!)

| Group | Branch pushed | Boxes (`p46c1_results/phase_b/*.json`) | Domain `[s_lo,s_hi] x [e_lo,e_hi]` | Initial tiles | EqTable |
| --- | --- | --- | --- | ---: | --- |
| `botb` | `staging/p46c2b-gcp-botb` | `bot_b3_a_L11`, `bot_b3_b_L11`, `bot_b4_L11` | `[0.5170,0.5184] x [1.200,1.375]` | 31 | `EqTableL11S35` |
| `m5` | `staging/p46c2b-gcp-m5` | `left_m5_a_L9`, `left_m5_b_L11` | `[0.5090,0.5120] x [1.150,1.330]` | 54 | `EqTableL9S25` + `L11S35` |
| `m7` | `staging/p46c2b-gcp-m7` | `left_m7_a_L11`, `left_m7_b_a_L11` | `[0.5120,0.5150] x [1.200,1.335]` | 54 | `EqTableL11S35` |
| `m8` | `staging/p46c2b-gcp-m8` | `left_m8_a_L11`, `left_m8_b_L11` | `[0.5150,0.5170] x [1.200,1.360]` | 64 | `EqTableL11S35` |

- **PC (`DESKTOP-M0F28A5`)** stays focused on Wave 1C SDPB solves (`left_m7_b_b`, `bot_b5`,
  `bot_b6`, `left_m9`, `left_m4`) + `batch1`/`batch2a` builds.
- **2-core devbox VM** stays focused on `LeftTopS*` single-correlator strips
  (`LeftTopS2..S6`, `batch3b`+).
- **GCP VM** handles all 4 mixed-box groups above + parallel builds of unclaimed
  `batch2b`, `batch3a`, `batch3b`, and `gcp-{botb,m5,m7,m8}`!

## Quickstart on GCP (`c3-standard-44` or `n2-standard-64`, Ubuntu 24.04, 150 GB balanced disk)

```bash
# 1. Provision VM from gcloud-authed PC (pd-balanced works on c3, n2, n2d, e2):
gcloud compute instances create p46-c2b-worker \
  --zone=us-central1-a \
  --machine-type=c3-standard-44 \
  --provisioning-model=SPOT \
  --instance-termination-action=STOP \
  --boot-disk-size=150GB \
  --boot-disk-type=pd-balanced \
  --image-family=ubuntu-2404-lts-amd64 \
  --image-project=ubuntu-os-cloud

# 2. SSH in and launch inside tmux (needs GITHUB_TOKEN with repo push scope):
gcloud compute ssh p46-c2b-worker --zone=us-central1-a --command '
  tmux new-session -d -s p46 "
    export GITHUB_TOKEN=<YOUR_GH_PAT>
    curl -sSfL -H \"Authorization: Bearer \$GITHUB_TOKEN\" \
      https://raw.githubusercontent.com/ChironTheCentaur/atlas-lean/tools/p46c2b-emitters/p46c2b_emitters/gcp_run_all.sh \
      -o ~/gcp_run_all.sh && chmod +x ~/gcp_run_all.sh
    ~/gcp_run_all.sh --mode all 2>&1 | tee ~/gcp_run_all.log
  "
'
```

## L=15 certs (added 2026-12-10)

L=15 certs need tiles about **4x narrower per side** than L=11 certs. The odd-channel Taylor remainders
in the iso check are 300-900x larger at L=15 on the same tile and shrink as width^3; with the L=11 grid,
0 of 29 L=15 tiles emitted (they failed `Mixed iso failed` in seconds, after ID and cone passed).

- `resolve_wave1c_specs` multiplies the template grid by `GRID_MULT_BY_L[15] = 4` and takes `p0` from the
  cert's `cone_p0` (L=15 certs use 60; the old hard-coded 48 makes the cone check fail on every tile).
  `main()` refuses a Wave 1C spec whose `p0` differs from its cert's `cone_p0`.
- Before the last bisection level, L=15 tiles also try the `(4,8)` iso grid (a few seconds per try).
- With `run_boxes.py`, pick `n_s, n_e` so L=15 tiles are at most about `0.0002 x 0.0004` (s x e), and pass
  `--max-bisect-depth 4`. Highly cancelling certs (bot_b6 near s=0.517, e=1.4) need tiles about
  `0.00006 x 0.00012`; thin SDPB boxes there should cancel less and allow larger tiles.
