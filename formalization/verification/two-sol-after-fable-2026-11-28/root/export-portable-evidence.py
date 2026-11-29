"""Preserve exact selected native rows and logs without copying dependency reports."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def digest(data):
    return hashlib.sha256(data).hexdigest()


evidence = json.loads((HERE / "CURRENT-EVIDENCE.json").read_text())
receipts = {}
for selected in evidence["verified_current_modules"]:
    receipt = selected["receipt"]
    if receipt not in receipts:
        path = ROOT / "build-reports" / (receipt + ".json")
        data = path.read_bytes()
        report = json.loads(data)
        receipts[receipt] = {
            "original_receipt_sha256": digest(data),
            "profile": {key: value for key, value in report.items() if key != "modules"},
            "rows": [],
            "_report": report,
        }
    entry = receipts[receipt]
    row = next(row for row in entry["_report"]["modules"]
               if row["module"] == selected["module"])
    assert row["returncode"] == 0
    assert row["source_sha256"] == selected["sha256"]
    assert digest((ROOT / selected["source"]).read_bytes()) == selected["sha256"]
    log = (ROOT / selected["log"]).read_bytes()
    destination = HERE / "native-evidence" / receipt / Path(selected["log"]).name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(log)
    entry["rows"].append({
        "native_row": row,
        "source": selected["source"],
        "portable_log": str(destination.relative_to(ROOT)),
        "log_sha256": digest(log),
        "audits": selected["audits"],
    })

for entry in receipts.values():
    del entry["_report"]
output = {
    "scope": "Exact successful current-source rows and logs selected by CURRENT-EVIDENCE.json. "
             "These are subsets of the hashed native receipts, not complete dependency reports. "
             "No full-root or CI claim; generated cache-hit rows retain their original provenance.",
    "register_sha256": evidence["register_sha256"],
    "receipts": receipts,
}
(HERE / "PORTABLE-EVIDENCE.json").write_text(json.dumps(output, indent=2) + "\n")
print(f"Exported {sum(len(e['rows']) for e in receipts.values())} exact native rows/logs")
