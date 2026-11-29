"""Generate the target or proof presentation over the finite-result front."""

from pathlib import Path
import argparse
import hashlib

parser = argparse.ArgumentParser()
parser.add_argument("part", choices=["target", "proof"])
args = parser.parse_args()
modules = Path("LogicLineages/NativeModule/PersistentMarking")
prefix = "Paper16AccessibilityMilestoneRawDepthChildFiniteSelection"
namespace = "LogicLineages.PersistentMarking."
module_prefix = "LogicLineages.NativeModule.PersistentMarking."
packet = (modules / "Paper16AccessibilityMilestoneHeadPacketV2.lean").read_text()
selected_target = (modules / "Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2.lean").read_text()
selected_proof = (modules / "Paper16AccessibilityMilestoneRawDepthChildSelectionProofV2.lean").read_text()
target_file = modules / f"{prefix}TargetsV1.lean"
proof_file = modules / f"{prefix}ProofV1.lean"

packet_opens = packet[packet.index("open FirstOrder"):packet.index("/-- The packet at")]
target_opens = selected_target[
    selected_target.index("open LogicLineages.ComputabilityKnowledge"):
    selected_target.index("structure MemoTransportLaws")
]
packet_signature = packet[
    packet.index("theorem exact_HeadLambdaJoinedMemoPacketAt"):
    packet.index(" := by\n  obtain", packet.index("theorem exact_HeadLambdaJoinedMemoPacketAt"))
]
packet_signature = packet_signature.replace(
    "theorem exact_HeadLambdaJoinedMemoPacketAt (", "def FiniteHeadPacket : Prop :=\n  ∀ ("
).replace(
    "(mk : Program 1 → Program 2)", "(support : IntrinsicResultSupported s)\n    (mk : Program 1 → Program 2)"
).replace(
    "InstanceFit (mk Vs)) :\n", "InstanceFit (mk Vs)),\n"
)
target_statements = selected_target[
    selected_target.index("def HeadJoinedRulesWithLeastLaws"):
    selected_target.index(f"end {namespace}")
]
target_statements = target_statements.replace(
    "    (mk : Program 1 → Program 2)", "    (support : IntrinsicResultSupported s)\n    (mk : Program 1 → Program 2)"
)

def wrap_base(text):
    return text.replace(
        "variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))",
        "finiteResultBase s (variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀)))"
    ).replace(
        "variableFrontWindow (selectedBiAuxType s T A.typeGuard) (lambdaClipWindow (atomTypeFront base₀))",
        "finiteResultBase s (variableFrontWindow (selectedBiAuxType s T A.typeGuard) (lambdaClipWindow (atomTypeFront base₀)))"
    ).replace(
        "variableFrontWindow (selectedBiAuxType s T tv) (lambdaClipWindow (atomTypeFront base₀))",
        "finiteResultBase s (variableFrontWindow (selectedBiAuxType s T tv) (lambdaClipWindow (atomTypeFront base₀)))"
    )

def rename_declarations(text):
    return text.replace("HeadJoinedRulesWithLeastLaws", "FiniteHeadJoinedRules").replace(
        "HeadLambdaWindowWithLeastLaws", "FiniteHeadLambdaWindow"
    ).replace("exact_HeadLambdaJoinedMemoPacketAt", "exact_FiniteHeadPacket")

def imports(text):
    return [
        line.replace("public import", "import")
        for line in text.splitlines()
        if line.startswith(("public import ", "import "))
    ]

if args.part == "target":
    ns = f"{namespace}{prefix}TargetsV1"
    initial_imports = list(dict.fromkeys(
        imports(packet) + imports(selected_target)
        + [f"import {module_prefix}Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1"]
    ))
    text = (
        "module\n\n"
        + "\n".join(line.replace("import ", "public import ", 1) for line in initial_imports)
        + f"\n\n/-! The original head packet reselected at the finite-result lexical leaf. -/\n"
        + f"\n@[expose] public section\n\nnamespace {ns}\n\n"
        + "\n".join(dict.fromkeys((packet_opens.strip() + "\n" + target_opens.strip()).splitlines()))
        + "\nopen Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2 (MemoTransportLaws)"
        + "\nopen Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase IntrinsicResultSupported)\n\n"
        + wrap_base(packet_signature) + "\n\n"
        + rename_declarations(wrap_base(target_statements))
        + f"end {ns}\n"
    )
    with target_file.open("x") as out:
        out.write(text)
else:
    ns = f"{namespace}{prefix}ProofV1"
    section = selected_proof[
        selected_proof.index("open FirstOrder"):
        selected_proof.index("theorem exact_HeadJoinedRulesWithLeastLaws")
    ]
    packet_body = packet[packet.index("  obtain ⟨oldI"):packet.index("#print axioms exact_HeadLambdaJoinedMemoPacketAt")]
    packet_body = wrap_base(packet_body)
    packet_body = packet_body.replace(
        "have baseFit := exact_VariableFrontWindowCalibrated",
        "have priorBaseFit := exact_VariableFrontWindowCalibrated"
    ).replace(
        "  let Va := unitAuxSyntax V tv",
        "  have baseFit := exact_FiniteResultBaseCalibration s _ support priorBaseFit\n  let Va := unitAuxSyntax V tv",
        1
    )
    selected_body = selected_proof[
        selected_proof.index("theorem exact_HeadJoinedRulesWithLeastLaws"):
        selected_proof.index(f"end {namespace}")
    ]
    selected_body = rename_declarations(wrap_base(selected_body)).replace(
        "intro xs s P valid seeds symmetric grammar included mk mkFit",
        "intro xs s P valid seeds symmetric grammar included support mk mkFit"
    ).replace(
        "xs s P valid seeds symmetric grammar included mk mkFit",
        "xs s P valid seeds symmetric grammar included support mk mkFit"
    ).replace(
        "(exact_OriginalFiniteCodesIncluded S K closed) mk",
        "(exact_OriginalFiniteCodesIncluded S K closed) (exact_FixedIntrinsicResultSupported S K) mk"
    )
    initial_imports = list(dict.fromkeys(
        imports(packet) + imports(selected_proof)
        + [f"import {module_prefix}Paper16AccessibilityMilestoneRawDepthChildFiniteTypeNumericProofV1"]
    ))
    target_hash = hashlib.sha256(target_file.read_bytes()).hexdigest()
    text = (
        f"module\n\npublic import {module_prefix}{prefix}TargetsV1\n"
        + "\n".join(initial_imports)
        + f"\n\n/-! Checked against the frozen finite-selection target SHA-256 `{target_hash}`. -/\n"
        + f"\npublic section\n\nnamespace {ns}\n\n"
        + packet_opens + section
        + f"\nopen {prefix}TargetsV1\n"
        + "open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)\n"
        + "open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeNumericProofV1\n\n"
        + "theorem exact_FiniteHeadPacket : FiniteHeadPacket := by\n"
        + "  intro xs s P valid seeds symmetric grammar included support mk mkFit\n"
        + packet_body
        + selected_body
        + "#print axioms exact_FiniteHeadPacket\n\n"
        + f"end {ns}\n"
    )
    with proof_file.open("x") as out:
        out.write(text)
