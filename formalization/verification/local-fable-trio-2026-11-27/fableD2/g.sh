#!/usr/bin/env bash
# Lane helper (Fable D2; copy of fableC/g.sh with the full log kept): gate the given modules (short
# names under NativeModule.PersistentMarking, prefix Paper16AccessibilityMilestone added) on the
# ThinkPad; print the receipt line and the errors / axiom lines of the newest log of each module.
# Usage (from ROOT): bash verification/local-fable-trio-2026-11-27/fableD2/g.sh N Mod1 [Mod2…]
n=$1; shift
here=verification/local-fable-trio-2026-11-27/fableD2
mods=()
for m in "$@"; do mods+=("LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone$m"); done
bash verification/remote-thinkpad/tp.sh gate "${mods[@]}" > "$here/gate-$n.log" 2>&1
echo "exit=$?"
command grep -v CACHE_HIT "$here/gate-$n.log" | command grep -E "COMPILE_|BUILD_RECEIPT|REMOTE_GATE|GATE_|rc=|receipt" | tail -${TAILN:-12}
for m in "$@"; do
  L=$(ls -t build-reports/*-"Paper16AccessibilityMilestone$m".log 2>/dev/null | head -1)
  echo "== $m: $L"
  command grep -n "error" -A${ERRCTX:-18} "$L" | head -${ERRMAX:-120}
  command grep -n "depends on axioms" -A3 "$L" | tr '\n' ' ' | sed 's/--/\n/g' | head -20
  echo
done
