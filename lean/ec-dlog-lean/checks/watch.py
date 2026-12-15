"""Run one subprocess, keeping resource records and guarding peak RSS."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

tag = sys.argv[1]
cap = int(os.environ.get('SOFT_RSS_MIB', '7552')) * 1024
duration = float(os.environ.get('CHECK_SECONDS', '7200'))
path = Path('logs') / (tag + '.resources')
begin = time.monotonic()
args = sys.argv[2:]
peak = 0
with path.open('w') as report:
    child = subprocess.Popen(args)
    print(f'pid {child.pid}', file=report, flush=True)
    statusfile = Path(f'/proc/{child.pid}/status')
    next_sample = 0
    while child.poll() is None:
        try:
            counters = {line.split(':',1)[0]: int(line.split()[1])
                        for line in statusfile.read_text().splitlines()
                        if line.startswith(('VmRSS:', 'VmHWM:', 'RssAnon:', 'RssFile:', 'VmSwap:'))}
        except (OSError, ValueError):
            continue
        current = counters.get('VmRSS', 0)
        peak = max(peak, counters.get('VmHWM', 0), current)
        elapsed = time.monotonic() - begin
        if elapsed >= next_sample:
            print(f'sample {elapsed:.1f} {current} {peak}', file=report, flush=True)
            next_sample = elapsed + 5
        if current >= cap or elapsed > duration:
            print(f'guard reached {elapsed:.1f} seconds {current} KiB', file=report, flush=True)
            child.terminate()
            try:
                child.wait(timeout=4)
            except subprocess.TimeoutExpired:
                child.kill()
            break
        time.sleep(.08)
    code = child.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f'elapsed_seconds {time.monotonic() - begin:.2f}\npeak_resident_kilobytes {max(peak,usage.ru_maxrss)}\nuser_seconds {usage.ru_utime:.2f}\nsystem_seconds {usage.ru_stime:.2f}\nexit_status {code}', file=report)
sys.exit(code if code >= 0 else 128-code)
