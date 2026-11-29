"""Add the explicit checked transport-target import to both selections."""

from hashlib import sha256
from pathlib import Path
from sys import argv

folder = Path("LogicLineages/NativeModule/PersistentMarking")
record = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
prefix = "Paper16AccessibilityMilestoneRawDepthChild"
namespace = "LogicLineages.NativeModule.PersistentMarking."
transport = prefix + "SelectionTargetsV2"
sections = ("FiniteSelection", "FiniteOpenRows", "FiniteFrontSelection", "FiniteFrontOpenRows")
part = argv[1]
assert part in ("Targets", "Proof")
pins = [folder / f"{transport}.lean", Path(__file__)]

for section in sections:
    stem = prefix + section
    previous = folder / f"{stem}{part}V1.lean"
    new = folder / f"{stem}{part}V2.lean"
    text = previous.read_text()
    for dependency in sections:
        for kind in ("Targets", "Proof"):
            oldname = prefix + dependency + kind + "V1"
            text = text.replace(oldname, oldname[:-1] + "2")
    if part == "Targets":
        imp = f"public import {namespace}{transport}"
        assert imp not in text
        text = text.replace("module\n\n", f"module\n\n{imp}\n", 1)
    else:
        target0 = folder / f"{stem}TargetsV1.lean"
        target1 = folder / f"{stem}TargetsV2.lean"
        digest = sha256(target1.read_bytes()).hexdigest()
        if "SHA-256" in text:
            old_digest = sha256(target0.read_bytes()).hexdigest()
            assert old_digest in text
            text = text.replace(old_digest, digest)
        else:
            text = text.replace("public section",
                f"/-! Frozen target SHA-256 `{digest}`. -/\n\npublic section", 1)
        if section.endswith("Selection"):
            imp = f"import {namespace}{transport}"
            if imp not in text:
                text = text.replace("module\n\n", f"module\n\n{imp}\n", 1)
    with new.open("x") as output:
        output.write(text)
    pins.extend([previous, new])

with (record / f"FINITE-SELECTION-{part.upper()}-V2.sha256").open("x") as output:
    for file in pins:
        output.write(f"{sha256(file.read_bytes()).hexdigest()}  {file}\n")
