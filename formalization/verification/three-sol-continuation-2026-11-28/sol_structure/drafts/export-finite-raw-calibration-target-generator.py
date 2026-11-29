"""Retain the actual guarded raw calibration with both existing numerical fits."""

from hashlib import sha256
from pathlib import Path
from sys import argv

part = argv[1]
assert part in ("Targets", "Proof")
source = Path("LogicLineages/NativeModule/PersistentMarking")
records = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
prefix = "Paper16AccessibilityMilestoneRawDepthChildFiniteFront"
destinations = {"Selection": (4, 5), "OpenRows": (5, 6)}

def replace(text, old, new, count=1):
    assert text.count(old) == count, old
    return text.replace(old, new)

pins = [Path(__file__)]
for section, (before, after) in destinations.items():
    stem = prefix + section + part
    old = source / f"{stem}V{before}.lean"
    new = source / f"{stem}V{after}.lean"
    text = old.read_text()
    for other, (from_version, to_version) in destinations.items():
        for file_part in ("Targets", "Proof"):
            dep = prefix + other + file_part
            text = text.replace(f"{dep}V{from_version}", f"{dep}V{to_version}")
    if part == "Targets":
        text = replace(text, "open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)",
            "open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration)")
        if section == "Selection":
            needle = "      ActualLeastCalibration s L ∧\n"
            assert text.count(needle) == 2
            text = text.replace(needle, needle + "      ActualRawCalibration xs s (guardedRaw raw) ∧\n", 1)
            last = text.rindex(needle)
            text = text[:last] + text[last:].replace(needle, needle + "      ActualRawCalibration xs s raw ∧\n", 1)
        text = replace(text, "      ActualLeastCalibration s A.least ∧",
            "      ActualLeastCalibration s A.least ∧\n      ActualRawCalibration S.entries s A.raw ∧")
    else:
        def target_hash(version):
            target = source / f"{prefix}{section}TargetsV{version}.lean"
            return sha256(target.read_bytes()).hexdigest()
        text = replace(text, target_hash(before), target_hash(after))
        if section == "Selection":
            text = replace(text, "open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)",
                "open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw exact_LiteralAtomicGuardedRaw)", 2)
            shadow = "open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw exact_LiteralAtomicGuardedRaw)"
            text = text.replace(shadow + "\n", "", 1)
            text = replace(text, "selected,guards,windowFit,hL,?_⟩",
                "selected,guards,windowFit,hL,exact_LiteralAtomicGuardedRaw xs s raw rawFit,?_⟩")
            text = replace(text, "selected,guards,windowFit,leastFit,closed⟩",
                "selected,guards,windowFit,leastFit,rawFit,closed⟩")
            text = replace(text, "selected,guards,windowFit,leastFit,?_⟩",
                "selected,guards,windowFit,leastFit,rawFit,?_⟩")
            text = replace(text, "transport, selected, guards, windowFit, leastFit, rules⟩",
                "transport, selected, guards, windowFit, leastFit, rawFit, rules⟩", 2)
        else:
            text = replace(text, "transport, selected, guards, windowFit, leastFit, rules⟩",
                "transport, selected, guards, windowFit, leastFit, rawFit, rules⟩")
            text = replace(text, "guards, windowFit, leastFit, headered",
                "guards, windowFit, leastFit, rawFit, headered")
    with new.open("x") as out:
        out.write(text)
    pins.extend([old, new])

with (records / f"FINITE-RAW-CALIBRATION-{part.upper()}.sha256").open("x") as out:
    for pin in pins:
        out.write(f"{sha256(pin.read_bytes()).hexdigest()}  {pin}\n")
