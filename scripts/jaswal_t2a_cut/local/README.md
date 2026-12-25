# c2720 cloud kit (local layout), 2026-12-25

The scripts the c2720 cloud batch actually runs. They assume this layout (create it on a fresh container):

    /home/user/atlas-lean      this repository, branch claude/project-thread-sgoqlv (engine B)
    /home/user/w/gen/          these files
    /home/user/w/dump-v2/<le|ge>/<type>/c*.tsv.gz   dumps (regenerable: dump_driver.sh)
    /home/user/w/state/cells-v2/<le|ge>/<type>/     markers: <cid>.done (json, engine digest + module sha256s), .fail, mods/<cid>.tgz
    /home/user/w/locks/        per-cell claims (pid takeover after a restart)

Copy Dump_ge_<T>.lean to /home/user/atlas-lean/scratch/ before dumping. Driver knobs (env): SHARD=k/n, SKIP_RE (regex of
cids left out), START_TRY (0..2, skip the narrow search passes), THIN_CHUNK + TPER (tree boxes per chunk / chunks per
module), GEN_PAR (search processes), RESUME=1 (keep an earlier split; modules already built are not rebuilt).
bundle.sh saves the state as one tar (BUNDLE_DEST). recompile.py rebuilds finished cells on the checkout's engine.
