"""Audit current selected sources against this round's focused native receipts."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRE = "LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone"
STEMS = (
    "CommonTupleArithmeticAccessibility", "CommonTupleAdmitted", "CommonTupleSuppliedRows", "CommonTupleContext", "CommonTupleContextual", "CommonTupleConstructor", "CommonTupleMatrixQueryFamily", "CommonTupleRawMatrix",
    "CommonTupleActual", "CommonTupleRawMatrixInduction", "CommonTupleConstructorMatrixChild", "CommonTupleMatrixArgumentParser",
    "CommonTupleTransparentStat", "CommonTupleStatJoined", "CommonTupleStatMarkIntro", "CommonTupleStatMarkPrefixRun", "CommonTupleStatRecipeRoot", "CommonTupleStatRootLeaf", "CommonTupleMatrixFocus", "CommonTupleTypedMatrixFocus", "CommonTupleFocusCheckedIntro",
    "CommonTupleStatEndpointCap",
    "CommonTupleStatBoundedRepack", "CommonTupleStatPartitionCounts", "CommonTupleStatRepackCap", "CommonTupleStatDirectFuelOpen",
    "CommonTupleStatListCodeBounds", "CommonTupleStatRepackBounds", "CommonTupleStatRankReplayLeaf", "CommonTupleStatDirectFieldBounds", "CommonTupleStatPoolLength",
    "CommonTupleFAbsReplayCore", "CommonTupleStatWitnessBase", "CommonTupleStatWitnessFuel", "CommonTupleStatPathFuel", "CommonTupleFAbsReplayLeaf", "CommonTupleStatWrappedFuel", "CommonTupleStatBinderCell", "CommonTupleStatPrefixCode", "CommonTupleStatWitnessSize", "CommonTupleStatRepeat", "CommonTupleStatSparseBounds", "CommonTupleStatDenseBounds", "CommonTupleStatScratchMemberBounds", "CommonTupleStatOwnerCapOpen", "CommonTupleStatSelectedCoverBounds", "CommonTupleSelectReplayLeaf", "CommonTupleContextFocus", "CommonTupleContextSkipRead", "CommonTupleFocusedConstructor", "CommonTupleTypedConstructor", "CommonTupleContextPrefixLoop", "CommonTupleStatMarkReplayLeaf", "CommonTupleConstructorOwnForward", "CommonTupleConstructorFallbackFrame", "CommonTupleConstructorContextTick", "CommonTupleConstructorLiteralForward", "CommonTupleConstructorWrappedForward", "CommonTupleCopyReplayLeaf", "CommonTupleAuxiliaryMatrix", "CommonTupleConstructorRoot", "CommonTupleConstructorDispatch",
    "CommonTupleConstructorCases", "CommonTupleVariableRows",
    "CommonTupleFrontRawCalibration", "CommonTupleLabelFront", "CommonTupleTargetTyping",
    "CommonTupleFrontParametric", "CommonTupleClosedFront",
    "CommonTupleMarkWindow", "CommonTupleNumberedStamp", "CommonTupleStatReplayLeaf", "CommonTupleBottomFront", "CommonTupleTypedRecipe", "CommonTupleReplayLeaf", "CommonTupleScopedInstLambdaActual", "CommonTupleSelectCopyLambdaRows", "CommonTupleConstructorSlot", "CommonTupleConstructorList", "CommonTupleSelectCopyHeadRows", "CommonTupleAnnotationRecipe", "CommonTupleSparseListContext", "CommonTupleTypedParallel", "CommonTupleClassMotive", "CommonTupleLeafRecipe", "CommonTupleRecipe", "CommonTupleCopyHeadRows", "MemoStructuralRefinement", "CommonTupleAuxiliarySharedLeast", "CommonTupleLambda", "CommonTupleAligned", "ArgumentShiftExchange", "StructuralStackValidatedPush", "CommonTupleBetaArgument", "SubstitutionInductionTargetsV3", "SubstitutionInductionProofV3", "OpenRowsTargetsV4", "OpenRowsProofV3", "SelectedProgramsTargetsV12", "SelectedProgramsProofV11", "SelectedAssemblyTargetsV4", "SelectedAssemblyProofV4", "CommonTupleBetaExists", "CommonTupleInstanceTyping", "CommonTupleHeadRows", "ConstructorCoordinatesScratchOriginProofV2",
    "CommonTupleApplicationRows", "CommonTupleRawClassNonAux", "CommonTupleRawClassProof",
    "CommonTupleFAbsRaw",
    "SharedExchange", "WrappedJoined", "ConstructorCoordinatesSortOriginProofV3",
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
# V1 same-byte historical pass204b no longer elaborates in current closure216b;
# preserve historical evidence, admit only its checked V2 successor here.
superseded_current = {PRE + "WrappedJoinedStatActualCountdownProofV1"}
selected = {}
for receipt in sys.argv[1:]:
    path = ROOT / "build-reports" / (receipt + ".json")
    report = json.loads(path.read_text())
    for row in report["modules"]:
        module = row["module"]
        if "Diagnostic" in module or module in superseded_current:
            continue
        if not any(module.startswith(PRE + stem) for stem in STEMS):
            continue
        source = Path(module.replace(".", "/") + ".lean")
        if row.get("returncode") != 0 or not (ROOT / source).exists():
            continue
        content = (ROOT / source).read_bytes()
        digest = hashlib.sha256(content).hexdigest()
        if digest != row["source_sha256"]:
            continue  # An archived earlier draft is not evidence for current bytes.
        assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", content.decode()), module
        log = Path(row["log"])
        if not log.is_absolute():
            log = ROOT / log
        audits = []
        for declaration, text in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log.read_text(), re.S
        ):
            axioms = [a.strip() for a in text.split(",") if a.strip()]
            assert set(axioms) <= allowed, (declaration, axioms)
            audits.append({"declaration": declaration, "axioms": axioms})
        if "Proof" in module.rsplit(".", 1)[1]:
            assert audits, module
        selected[module] = {
            "module": module, "source": str(source), "sha256": digest,
            "receipt": receipt, "returncode": 0,
            "log": str(log.relative_to(ROOT)), "audits": audits,
        }

frozen = json.loads((HERE / "FROZEN.json").read_text())
for name, digest in frozen.items():
    source = ROOT / "LogicLineages/NativeModule/PersistentMarking" / (name if name.endswith(".lean") else name + ".lean")
    assert hashlib.sha256(source.read_bytes()).hexdigest() == digest, name
for line in (HERE.parent / "sol_wrapped/FROZEN-SHA256.txt").read_text().splitlines():
    digest, source = line.split(maxsplit=1)
    assert hashlib.sha256((ROOT / source).read_bytes()).hexdigest() == digest, source
exchange_manifest = (HERE.parent / "sol_exchange/TARGET-SOURCES.md").read_text()
exchange_targets = re.findall(
    r"`(Paper16\w+TargetsV\d+\.lean)`[\s,]*SHA-256\s*`([a-f0-9]{64})`",
    exchange_manifest,
)
for name, digest in exchange_targets:
    source = ROOT / "LogicLineages/NativeModule/PersistentMarking" / name
    assert hashlib.sha256(source.read_bytes()).hexdigest() == digest, name

register_path = ROOT / "CURRENT-COMPARISON-TARGETS.json"
register = json.loads(register_path.read_text())
assert register["status_counts"] == {"pending": 0, "checked": 167}
assert register["numbered_statement_count"] == 167
rows = list(selected.values())
evidence = {
    "at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "checked_statements": 167, "pending_statements": 0,
    "register_sha256": hashlib.sha256(register_path.read_bytes()).hexdigest(),
    "verified_current_modules": rows,
    "standard_only_audits": sum(len(row["audits"]) for row in rows),
    "main_frozen_targets_intact": len(frozen),
    "exchange_frozen_target_entries_intact": len(exchange_targets),
    "scope": "Focused current-byte native passes plus reused checked dependencies, including passes before a later module failed. These are module counts, not new numbered statements. Earlier checkpoint is separate. No full-root/CI claim.",
}
(HERE / "CURRENT-EVIDENCE.json").write_text(json.dumps(evidence, indent=2) + "\n")
print(f"{len(rows)} current modules; {evidence['standard_only_audits']} standard-only audits; register167/167")
