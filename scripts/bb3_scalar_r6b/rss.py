"""Run a command; print wall seconds and the peak RSS of its largest descendant (RUSAGE_CHILDREN ru_maxrss)."""
import resource, subprocess, sys, time
t = time.time(); r = subprocess.run(sys.argv[1:])
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"RSS_PEAK_GiB={ru.ru_maxrss/2**20:.2f} WALL_s={time.time()-t:.0f} EXIT={r.returncode}", file=sys.stderr, flush=True)
sys.exit(r.returncode)
