# Wave 1C emit wrappers

`run_boxes.py` drives `gcp_parallel_bundle.py` (tools/p46c2b-emitters) over an explicit box list.
Each box entry: `[mod_prefix, name_prefix, json_name, s_lo, s_hi, e_lo, e_hi, n_s, n_e]`.
L and cone_p0 are read from the cert JSON; the wrapper refuses a rectangle outside the JSON box
or a cert whose verdict is not EXCLUDED.

Bot boxes (certs on data/p46c1-cert-results):

    python3 -I run_boxes.py <tools/p46c2b-emitters> boxes_bot.json --group wave1c \
      --phase-b-dir <p46c1_results/phase_b> --out-dir out/Criticality --manifest-dir out --workers N

The cloud run already emitted BotB5A00 and BotB5A01; the rest of the 40 initial tiles are open.
`left_m7_b_b_corner_L11.json` is the cloud-solved SDPB cert behind the Corner tiles
([0.5135,0.515]x[1.35375,1.36125], L=11); copy it into the phase_b dir to re-emit them.
`retry_tile.py` re-runs one failed tile at a deeper bisection depth.
