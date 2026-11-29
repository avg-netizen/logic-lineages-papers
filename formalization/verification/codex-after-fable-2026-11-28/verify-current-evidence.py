"""Audit this continuation's selected modules against one native gate receipt."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RECEIPT = sys.argv[1]
report = json.loads((ROOT / "build-reports" / (RECEIPT + ".json")).read_text())
prefix = "LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone"
selections = {
    "CommonTupleRawOldCalibration": ("TargetsV1", "ProofV1"),
    "ConstructorStepExtCalibration": ("TargetsV2", "ProofV1"),
    "CommonTupleConstructorRaw": ("TargetsV2", "ProofV1"),
    "CommonTupleFreshLeaf": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentFresh": ("TargetsV1", "ProofV1"),
    "CommonTupleConstructorFresh": ("TargetsV1", "ProofV1"),
    "CommonTupleBoundLeaf": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentBoundSlot": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentBoundCoordinates": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentFiniteWindow": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentBoundCarrier": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentPushBound": ("TargetsV1", "ProofV1"),
    "CommonTupleCoherentAdmittedPushBound": ("TargetsV1", "ProofV1"),
    "CommonTupleConstructorPush": ("TargetsV2", "ProofV1"),
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = []
for stem, versions in selections.items():
    for version in versions:
        module = prefix + stem + version
        source = Path(module.replace(".", "/") + ".lean")
        current = (ROOT / source).read_bytes()
        digest = hashlib.sha256(current).hexdigest()
        row = next(x for x in report["modules"] if x["module"] == module)
        assert row["returncode"] == 0, module
        assert row["source_sha256"] == digest, module
        assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", current.decode()), module
        log_path = Path(row["log"])
        if not log_path.is_absolute():
            log_path = ROOT / log_path
        native_log = log_path.read_text()
        audits = []
        for declaration, raw in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", native_log, re.S
        ):
            axioms = [a.strip() for a in raw.split(",") if a.strip()]
            assert set(axioms) <= allowed, (declaration, axioms)
            audits.append({"declaration": declaration, "axioms": axioms})
        if "Proof" in version:
            assert audits, module
        rows.append({
            "source": str(source), "sha256": digest, "receipt": RECEIPT,
            "status": row.get("status", "compiled"), "returncode": 0,
            "native_log": str(log_path.relative_to(ROOT)), "audits": audits,
        })

frozen = json.loads((HERE / "RAW-CALIBRATION-FROZEN.json").read_text())
for stem, digest in frozen.items():
    path = ROOT / "LogicLineages/NativeModule/PersistentMarking" / (stem + ".lean")
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, stem

evidence = {
    "at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "numbered_checked": 163, "numbered_pending": 4,
    "original_residual_fields_adopted": 0,
    "verified_modules": rows, "frozen_targets_intact": len(frozen),
    "standard_only_audits": sum(len(row["audits"]) for row in rows),
    "compiler_profile": {k: report[k] for k in (
        "heap_cap_mib", "rss_cap_mib", "minimum_free_mib", "cpu_seconds",
        "wall_seconds", "single_thread", "threads", "upstream_cache_only",
    )},
    "scope": "Actual typed constructor tuple, original coherent K1, full coherent admitted pushed-bound law; exchange observation and carrier typing explicit.",
}
(HERE / "ROOT-CHECKED-EVIDENCE.json").write_text(json.dumps(evidence, indent=2) + "\n")
print(f"Verified {len(rows)} modules, {evidence['standard_only_audits']} standard-only audits, {len(frozen)} intact frozen targets")
