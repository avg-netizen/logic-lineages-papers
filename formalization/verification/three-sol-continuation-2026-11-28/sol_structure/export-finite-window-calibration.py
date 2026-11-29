"""Export calibration already computed on the very same finite window."""

from hashlib import sha256
from pathlib import Path
from sys import argv

part = argv[1]
assert part in ("Targets", "Proof")
source = Path("LogicLineages/NativeModule/PersistentMarking")
records = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
prefix = "Paper16AccessibilityMilestoneRawDepthChildFiniteFront"
destinations = {"Selection": (2, 3), "OpenRows": (3, 4)}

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
        text = replace(text, "(ActualRawSyntax)", "(ActualRawSyntax ActualPackedWindow)")
        if section == "Selection":
            text = replace(text, "OpenRankTypeGuards P Tg tv ∧", "OpenRankTypeGuards P Tg tv ∧\n      ActualPackedWindow s W ∧", 2)
        text = replace(text, "OpenRankTypeGuards (sourceWindow K) Tg A.typeGuard ∧",
            "OpenRankTypeGuards (sourceWindow K) Tg A.typeGuard ∧\n      ActualPackedWindow s Q ∧")
    else:
        def target_hash(version):
            target = source / f"{prefix}{section}TargetsV{version}.lean"
            return sha256(target.read_bytes()).hexdigest()
        text = replace(text, target_hash(before), target_hash(after))
        if section == "Selection":
            text = replace(text, "coherent,selected,guards,?_⟩", "coherent,selected,guards,windowFit,?_⟩")
            text = replace(text, "stable,selected,guards,closed⟩", "stable,selected,guards,windowFit,closed⟩")
            text = replace(text, "⟨reverse,ends,stable⟩,selected,guards,?_⟩", "⟨reverse,ends,stable⟩,selected,guards,windowFit,?_⟩")
            text = replace(text, "transport, selected, guards, rules⟩", "transport, selected, guards, windowFit, rules⟩", 2)
        else:
            text = replace(text, "transport, selected, guards, rules⟩", "transport, selected, guards, windowFit, rules⟩")
            text = replace(text, "guards, headered, noGround", "guards, windowFit, headered, noGround")
    with new.open("x") as out:
        out.write(text)
    pins.extend([old, new])

with (records / f"FINITE-WINDOW-CALIBRATION-{part.upper()}.sha256").open("x") as out:
    for pin in pins:
        out.write(f"{sha256(pin.read_bytes()).hexdigest()}  {pin}\n")
