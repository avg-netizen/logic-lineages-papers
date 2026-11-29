#!/usr/bin/env bash
# Lane helper: gate the given modules (short names under NativeModule.PersistentMarking) on the
# ThinkPad and print the receipt line plus the errors of the newest log of each module.
# Usage (from ROOT): bash verification/local-fable-trio-2026-11-27/fableC2/g.sh Mod1 [Mod2…]
mods=()
for m in "$@"; do mods+=("LogicLineages.NativeModule.PersistentMarking.$m"); done
bash verification/remote-thinkpad/tp.sh gate "${mods[@]}" 2>&1 | grep -v CACHE_HIT | grep -E "COMPILE_|BUILD_RECEIPT|REMOTE_GATE|GATE_|rc=" 
for m in "$@"; do
  L=$(ls -t build-reports/*-"$m".log 2>/dev/null | head -1)
  echo "== $m: $L"
  grep -n "error" -A${ERRCTX:-16} "$L" | head -${ERRMAX:-150}
  grep -n "depends on axioms" -A3 "$L" | tr '\n' ' ' | sed 's/--/\n/g' | head -20
  echo
done
