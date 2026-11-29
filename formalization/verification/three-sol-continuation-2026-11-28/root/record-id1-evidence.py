"""Record current exact native sources from this continuation's existing receipts.

This performs source/log/profile checks locally; it never invokes Lean or changes
the numbered register. A failed packet may supply successful dependency rows.
"""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
evidence = HERE / "ID1-INFINITARY-EVIDENCE.json"
data = json.loads(evidence.read_text())
records = {row["module"]: row for row in data["suppliers"]}
receipts = []
for driver in sorted(HERE.glob("remote-independent-driver-*.log")):
    for line in driver.read_text().splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            continue
        receipts.extend(item.get("receipt", []))
for receipt in dict.fromkeys(receipts):
    native = json.loads((ROOT / receipt).read_text())
    for key, expected in {"heap_cap_mib": 4096, "rss_cap_mib": 4096,
                          "minimum_free_mib": 2048, "cpu_seconds": 90,
                          "wall_seconds": 180, "threads": 1}.items():
        assert native[key] == expected, (receipt, key, native[key])
    for row in native["modules"]:
        module = row["module"]
        if (not module.split(".")[-1].startswith("Paper16ID1") or
                row.get("returncode") != 0 or not row.get("log") or "seconds" not in row):
            continue
        source = ROOT / (module.replace(".", "/") + ".lean")
        if hashlib.sha256(source.read_bytes()).hexdigest() != row["source_sha256"]:
            continue
        log = (ROOT / row["log"]).read_text()
        audits = []
        for name, words in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
            axioms = [word.strip() for word in words.split(",") if word.strip()]
            assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
            audits.append({"declaration": name, "axioms": axioms})
        for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
            audits.append({"declaration": name, "axioms": []})
        if audits:
            records[module] = {"module": module, "receipt": receipt,
                               "source_sha256": row["source_sha256"],
                               "native_row": row, "axiom_audits": audits}
for module, row in list(records.items()):
    source = ROOT / (module.replace(".", "/") + ".lean")
    if hashlib.sha256(source.read_bytes()).hexdigest() != row["source_sha256"]:
        del records[module]
data["suppliers"] = list(records.values())
evidence.write_text(json.dumps(data, indent=2) + "\n")
print(json.dumps({"exact_current_suppliers": len(records),
                  "standard_only_axiom_reports": sum(len(row["axiom_audits"]) for row in records.values()),
                  "numbered_checked": data["numbered_checked"],
                  "numbered_pending": data["numbered_pending"]}))
