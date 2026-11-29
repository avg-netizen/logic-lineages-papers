"""Reselect the same finite packet with a calibrated dispatch-leaf wrapper."""

from hashlib import sha256
from pathlib import Path
import argparse

parser = argparse.ArgumentParser()
parser.add_argument("part", choices=["targets", "proofs"])
args = parser.parse_args()
folder = Path("LogicLineages/NativeModule/PersistentMarking")
record = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
prefix = "Paper16AccessibilityMilestoneRawDepthChildFinite"
ns = "LogicLineages.NativeModule.PersistentMarking."
declarations = {
    "FiniteHeadLiteralWindowOpenRows": "FiniteFrontLiteralWindowOpenRows",
    "FiniteHeadLambdaWindow": "FiniteFrontLambdaWindow",
    "FiniteHeadJoinedRules": "FiniteFrontJoinedRules",
    "FiniteHeadPacket": "FiniteFrontPacket",
}

def name(section, part):
    return f"{prefix}{section}{part}V1"

def names(text):
    for old, new in declarations.items():
        text = text.replace(old, new)
    for section in ("Selection", "OpenRows"):
        for part in ("Targets", "Proof"):
            text = text.replace(name(section, part), name(f"Front{section}", part))
    return text

def one(text, old, new, count=1):
    assert text.count(old) == count, old
    return text.replace(old, new)

fit = """(front : (Nat → Program 3) → Nat → Program 3)
    (frontFit : ∀ (xs : Entries) (heads : List Nat) (leaves : Nat → Program 3),
      LeafFit (NumberedWindowRootDispatchAlgorithm.fixed xs heads) leaves → LeafFit (NumberedWindowRootDispatchAlgorithm.fixed xs heads) (front leaves))"""
fit_opens = """open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)

"""
fit_imports = (
    "public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchNumericProof\n"
    "public import LogicLineages.PersistentMarking.NumberedWindowRootDispatchAlgorithm\n"
)

def generate(section, part):
    previous = folder / f"{name(section, part)}.lean"
    target = folder / f"{name(f'Front{section}', part)}.lean"
    text = names(previous.read_text())
    text = text.replace("headFrontLeaf leaves", "headFrontLeaf (front leaves)")
    if part == "Targets":
        anchor = "def FiniteFrontPacket" if section == "Selection" else "def FiniteFrontLiteralWindowOpenRows"
        if section == "OpenRows":
            imports_end = text.index("\n/-!")
            text = text[:imports_end] + fit_imports + text[imports_end:]
        text = text.replace(anchor, fit_opens + anchor, 1)
        text = text.replace(": Prop :=\n  ∀ (", ": Prop :=\n  ∀ " + fit + "\n    (")
        text = text.replace("The original head packet reselected at the finite-result lexical leaf.",
            "Reselection over an arithmetic dispatch leaf front preserving the fixed dispatch calibration.")
        text = text.replace("The finite-result window with the original structural and open rows.",
            "The finite-result window with a calibrated dispatch leaf front and the original structural and open rows.")
    else:
        target_path = folder / f"{name(f'Front{section}', 'Targets')}.lean"
        digest = sha256(target_path.read_bytes()).hexdigest()
        target_note = f"/-! Checked against the frozen finite-front target SHA-256 `{digest}`. -/"
        first_note = text.find("/-!")
        if first_note != -1:
            text = text[:first_note] + target_note + text[text.index("-/", first_note) + 2:]
        else:
            text = text.replace("public section", target_note + "\n\npublic section", 1)
        text = text.replace("  intro S K closed\n", "  intro front frontFit S K closed\n")
        if section == "Selection":
            text = one(text, "  intro xs s P valid", "  intro front frontFit xs s P valid", 2)
            text = one(text, "(exact_HeadFrontLeafFit xs s.window.2 leaves orig.fit)",
                "(exact_HeadFrontLeafFit xs s.window.2 (front leaves) (frontFit xs s.window.2 leaves orig.fit))")
            text = one(text, "exact_FiniteFrontPacket xs", "exact_FiniteFrontPacket front frontFit xs")
            text = one(text, "exact_FiniteFrontJoinedRules S", "exact_FiniteFrontJoinedRules front frontFit S")
        else:
            text = one(text, "exact_FiniteFrontLambdaWindow S K closed",
                "exact_FiniteFrontLambdaWindow front frontFit S K closed")
            text = one(text, "baseM _ _ leaves other _ raw leastCode stored3 c",
                "baseM _ _ (front leaves) other _ raw leastCode stored3 c", 2)
    with target.open("x") as output:
        output.write(text)
    return previous, target

part = "Targets" if args.part == "targets" else "Proof"
pins = [Path(__file__)]
for section in ("Selection", "OpenRows"):
    pins.extend(generate(section, part))
leaf_target = folder / "Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1.lean"
pins.extend([leaf_target])
with (record / f"FINITE-FRONT-{part.upper()}-V1.sha256").open("x") as output:
    for path in pins:
        output.write(f"{sha256(path.read_bytes()).hexdigest()}  {path}\n")
