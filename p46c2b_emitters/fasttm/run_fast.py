"""Run any emitter entry script with the fasttm hot path swapped in.
usage: python3 -I run_fast.py <emitters_dir> <script.py> [args...]
FASTTM_CHECK=1 also runs the pure-Python path and raises on any difference."""
import sys, runpy, os
tools = os.path.abspath(sys.argv[1]); script = sys.argv[2]
sys.path.insert(0, tools); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fastpatch  # noqa: E402,F401
sys.argv = [script] + sys.argv[3:]
runpy.run_path(script, run_name="__main__")
