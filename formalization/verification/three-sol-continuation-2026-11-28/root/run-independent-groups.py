"""Run a root-owned, serialized native queue; continue past unrelated failures.

Usage: python3 run-independent-groups.py local|remote NUMBER QUEUE.json
Queue: [[label, [module basename, ...]], ...]. This only schedules the existing
gate wrappers; their locks, source checks, native cache and resource limits own
all proof acceptance. Preflight counts are scheduling hints, not acceptance.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("native_check", ROOT / "scripts/check.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
host, number, queue_path = sys.argv[1:]
assert host in ("local", "remote")
prefix = "LogicLineages.NativeModule.PersistentMarking."
failed = {}

def digest(module):
    return hashlib.sha256(check.source_for(module).read_bytes()).hexdigest()

def emit(value):
    print(json.dumps(value), flush=True)

completed_labels = set()
empty_since = None
while True:
    # Re-read only between groups so root can prioritize a repaired dependency
    # without interrupting a compiler or starting a second gate on this host.
    pending = [(label, names) for label, names in json.loads(Path(queue_path).read_text())
               if label not in completed_labels]
    if not pending:
        # No checker is running during this short handoff window. Accept new
        # root-authored priorities without interrupting a proof or replaying work.
        if empty_since is None:
            empty_since = time.monotonic()
        if time.monotonic() - empty_since >= 120:
            break
        time.sleep(5)
        continue
    empty_since = None
    label, names = pending[0]
    completed_labels.add(label)
    modules = [name if name.startswith("LogicLineages.") else prefix + name for name in names]
    try:
        order, _, _, _ = check.plan_sources(modules)
        blockers = [m for m in order if m in failed and digest(m) == failed[m]]
        if blockers:
            emit({"deferred": label, "failed_dependencies": blockers})
            continue
        old = [m for m in order if "Paper16" not in m and not
               (check.BUILD / (m.replace(".", "/") + ".checked.json")).is_file()]
        if host == "local" and len(old) > 16:
            emit({"deferred": label, "old_uncached": len(old), "old_examples": old[:5]})
            continue
    except Exception as exc:
        emit({"preflight_failed": label, "error": str(exc)})
        continue
    log = HERE / f"{host}-independent-{number}-{label}.log"
    command = (["nice", "-n19", "bash", "verification/local-fable-trio-2026-11-27/gate.sh", "mathlib"]
               if host == "local" else ["bash", "verification/remote-thinkpad/tp.sh", "gate"])
    emit({"starting": label, "modules": names, "old_uncached": len(old)})
    with log.open("w") as stream:
        result = subprocess.run(command + modules, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    output = log.read_text()
    receipts = re.findall(r"BUILD_RECEIPT (\S+)", output)
    for receipt in receipts:
        for row in json.loads((ROOT / receipt).read_text()).get("modules", []):
            if row.get("returncode") != 0:
                failed[row["module"]] = row["source_sha256"]
    emit({"finished": label, "returncode": result.returncode, "receipt": receipts,
          "compiled_requested": [m for m in modules if "COMPILE_PASS " + m + "\n" in output],
          "cached_requested": [m for m in modules if "CACHE_HIT " + m + "\n" in output],
          "log": str(log.relative_to(ROOT))})
