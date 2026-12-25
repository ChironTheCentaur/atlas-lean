# Cloud shards of the PC's ordinary charts (engine B)

Agreed 12-25 16:40Z with the thread "Finish Jaswal formalization". The PC builds charts 3 to 5 times slower than a
cloud container, so the 896 of its 1,164 charts whose grid families have built in a 15 GB container (about 1,190
cloud builds, the only OOM on 26x26x13) go to five cloud shards. The PC keeps `pc_remainder.tsv`: all of 26-25,
27-26 and 29-24 (15-grids), plus every 26x26x13, 26x26x26 and 22x22x18 chart of the other files.

| shard | files | charts |
|---|---|---|
| S1 | 30-27, 30-26 | 196 |
| S2 | 30-25, 30-24 | 196 |
| S3 | 29-27, 29-26 | 180 |
| S4 | 29-25, 28-26 | 180 |
| S5 | 28-25, 28-27 | 144 |
| PC | `pc_remainder.tsv` | 268 |

`python3 -I make_shards.py` checks the split as sets of chart names: the six lists are disjoint and their
union is the 1,164 canonical rows of the 13 PC files. It prints `SHARDS_OK`. Planted controls: `--plant drop`
and `--plant dup` both print `SHARDS_BAD` and exit 1.

Run a shard: `bash shard_build.sh S<k> <your jaswal-sp4-data branch>`. It needs ~/atlas-lean on this branch
(check_engine.py: `ENGINE_B_OK 62beb263...`) with the Mathlib cache, and ~/jaswal-sp4-data on your own branch.
One worker only, because the peak is up to 12.7 GB. It pushes `ordinary-oleans-B/<S>/part_<ts>.tar` (+ .sha256)
every 45 min and `ordinary-oleans-B/<file>.tgz` (+ .sha256) per finished file, in the same format as the
lxv92q bundles. Each `.done` records the engine-B digest. When a shard finishes, send the parent thread its
branch, the bundle commits and the `ENGINE_B_DONE n of n` line from `sup.log`.
