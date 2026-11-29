#!/bin/bash
# usage: ns.sh NAME...  — print files declaring `namespace ….NAME` (lane helper, read-only)
cd "$(dirname "$0")/../../.."
for n in "$@"; do
  command grep -rlE "^namespace .*\.$n\$|^namespace $n\$" LogicLineages | sed "s|^|$n: |"
done
