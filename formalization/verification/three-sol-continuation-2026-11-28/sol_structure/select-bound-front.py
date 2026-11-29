"""Select the calibrated finite window with concrete bound lexical and exchange checks."""

from hashlib import sha256
from pathlib import Path
from sys import argv

part = argv[1]
assert part in ("Targets", "Proof")
root = Path("LogicLineages/NativeModule/PersistentMarking")
record = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
old_prefix = "Paper16AccessibilityMilestoneRawDepthChildFiniteFront"
new_prefix = "Paper16AccessibilityMilestoneRawDepthChildBoundFront"
module = "LogicLineages.NativeModule.PersistentMarking."
sections = {"Selection": 4, "OpenRows": 5}

def replace(text, old, new, count=1):
    assert text.count(old) == count, old
    return text.replace(old, new)

def add_imports(text, names, public=False):
    directive = "public import " if public else "import "
    dependencies = "".join(f"{directive}{module}{name}\n" for name in names)
    return text.replace("module\n\n", f"module\n\n{dependencies}", 1)

leaf_target = "Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1"
edge_target = "Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1"
observer_target = "Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1"
observer_proof = "Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoProofV1"
keep_proof = "Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveProofV1"
leaf_numeric = "Paper16AccessibilityMilestoneStructuralStackLexicalLeafNumericProofV1"
edge_proof = "Paper16AccessibilityMilestoneStructuralStackBoundExchangeProofV1"

def update_base(text):
    forms = ("Tg", "(selectedBiAuxType s T tv)", "(selectedBiAuxType s T A.typeGuard)")
    for name in forms:
        base = f"variableFrontWindow {name} (lambdaClipWindow (atomTypeFront base₀))"
        lexical = f"variableFrontWindow {name} (boundFrontWindow {name} (lambdaClipWindow (atomTypeFront base₀)))"
        text = text.replace(base, lexical)
    return text

def update_names(text):
    for section, old_version in sections.items():
        for kind in ("Targets", "Proof"):
            text = text.replace(f"{old_prefix}{section}{kind}V{old_version}",
                f"{new_prefix}{section}{kind}V1")
    for suffix in ("Packet", "JoinedRules", "LambdaWindow", "LiteralWindowOpenRows"):
        text = text.replace(f"FiniteFront{suffix}", f"BoundFront{suffix}")
    return text

def new_target(text, section):
    text = add_imports(text, [leaf_target, edge_target, observer_target], public=True)
    anchor = "open NumberedWindowCopyAlgorithm (Entries)"
    text = text.replace(anchor,
        f"open {leaf_target} (boundFrontWindow)\nopen {edge_target} (boundEdgeFront)\n"
        f"open {observer_target} (boundObserver)\n{anchor}", 1)
    text = update_base(text)
    text = text.replace("joinedBiAuxBase s baseX base", "joinedBiAuxBase s (boundEdgeFront baseX) base")
    text = text.replace("joinedBiAuxBase s X base", "joinedBiAuxBase s (boundEdgeFront X) base")
    if section == "OpenRows":
        text = replace(text, "      ActualLeastCalibration s A.least ∧",
            "      ActualLeastCalibration s A.least ∧\n      Preserves (recursiveTypedMemo Base) boundObserver ∧")
        text = text.replace(f"open {observer_target} (boundObserver)",
            f"open {observer_target} (boundObserver)\nopen NumberedWindowInternalLiteralRoundObserverTargets (Preserves)", 1)
    return text

def new_selection_proof(text):
    text = add_imports(text, [leaf_numeric, edge_proof])
    anchor = f"open {new_prefix}SelectionTargetsV1"
    text = replace(text, anchor,
        f"{anchor}\nopen {leaf_target} (boundFrontWindow)\nopen {edge_target} (boundEdgeFront)\n"
        f"open {leaf_numeric} (exact_BoundFrontWindowCalibrated)\n"
        f"open {edge_proof} (exact_BoundEdgeFrontCalibrated)")
    text = replace(text, "  obtain ⟨baseX,_,baseXFit,_,_⟩ := exact_SelectedPackedScalarEdge s",
        "  obtain ⟨beforeX,_,beforeXFit,_,_⟩ := exact_SelectedPackedScalarEdge s\n"
        "  let baseX := boundEdgeFront beforeX\n  have baseXFit := exact_BoundEdgeFrontCalibrated s beforeX beforeXFit")
    old_numeric = """  have priorBaseFit := exact_VariableFrontWindowCalibrated s Tg (lambdaClipWindow (atomTypeFront base₀)) typeFit₀
    (exact_LambdaClipWindowCalibrated s (atomTypeFront base₀)
      (exact_TypeFrontCalibrated s (typeFront 3 1 base₀)
        (exact_TypeFrontCalibrated s base₀ baseFit₀).2).1)"""
    new_numeric = """  have clippedFit := exact_LambdaClipWindowCalibrated s (atomTypeFront base₀)
    (exact_TypeFrontCalibrated s (typeFront 3 1 base₀)
      (exact_TypeFrontCalibrated s base₀ baseFit₀).2).1
  have lexicalFit := exact_BoundFrontWindowCalibrated s Tg _ typeFit₀ clippedFit
  have priorBaseFit := exact_VariableFrontWindowCalibrated s Tg _ typeFit₀ lexicalFit"""
    text = replace(text, old_numeric, new_numeric)
    text = replace(text, "U,leaves,oldOtherLeaf,baseX,base₀", "U,leaves,oldOtherLeaf,beforeX,base₀")
    text = text.replace("joinedBiAuxBase s X base", "joinedBiAuxBase s (boundEdgeFront X) base")
    text = replace(text, "s P valid.2.1 X base", "s P valid.2.1 (boundEdgeFront X) base", 3)
    return update_base(text)

def new_open_rows_proof(text):
    text = add_imports(text, [observer_proof, keep_proof])
    anchor = f"open {new_prefix}OpenRowsTargetsV1"
    text = replace(text, anchor,
        f"open {leaf_target} (boundFrontWindow)\nopen {edge_target} (boundEdgeFront)\n"
        f"open {observer_proof} (exact_SelectedMemoPreservesBound)\n"
        f"open {keep_proof} (exact_BoundFrontKeepsStoredType exact_BoundFrontKeepsNoGroundLambda)\n{anchor}")
    text = replace(text, "  let inner := lambdaClipWindow (atomTypeFront base₀)",
        "  let clipped := lambdaClipWindow (atomTypeFront base₀)\n  let inner := boundFrontWindow Tg clipped")
    text = replace(text, "(exact_VariableFrontKeepsNoGroundLambda Tg inner (exact_OpenLambdaClipWindow (atomTypeFront base₀)))",
        "(exact_VariableFrontKeepsNoGroundLambda Tg inner\n"
        "        (exact_BoundFrontKeepsNoGroundLambda Tg clipped (exact_OpenLambdaClipWindow (atomTypeFront base₀))))")
    for tag, arity in ((1, 2), (3, 1)):
        text = replace(text, f"(exact_VariableFrontKeepsStoredType {tag} {arity} Tg inner\n      (exact_LambdaClip",
            f"(exact_VariableFrontKeepsStoredType {tag} {arity} Tg inner\n      (exact_BoundFrontKeepsStoredType {tag} {arity} Tg clipped\n        (exact_LambdaClip")
    text = replace(text, "(exact_OpenTypeFront 1 2 (typeFront 3 1 base₀))))",
        "(exact_OpenTypeFront 1 2 (typeFront 3 1 base₀)))))")
    text = replace(text, "(exact_OpenTypeFront 3 1 base₀))))",
        "(exact_OpenTypeFront 3 1 base₀)))))")
    text = replace(text, "guards, windowFit, leastFit, headered",
        "guards, windowFit, leastFit, exact_SelectedMemoPreservesBound s X base Tg V A.typeGuard baseM, headered")
    text = replace(text, "A s X base T V baseM", "A s (boundEdgeFront X) base T V baseM")
    text = replace(text, "A s X inner", "A s (boundEdgeFront X) inner")
    text = replace(text, "A s X\n    base", "A s (boundEdgeFront X)\n    base")
    return text

pins = [Path(__file__)]
for section, old_version in sections.items():
    old = root / f"{old_prefix}{section}{part}V{old_version}.lean"
    new = root / f"{new_prefix}{section}{part}V1.lean"
    text = update_names(old.read_text())
    if part == "Targets":
        text = new_target(text, section)
    else:
        old_target = root / f"{old_prefix}{section}TargetsV{old_version}.lean"
        new_target_path = root / f"{new_prefix}{section}TargetsV1.lean"
        text = replace(text, sha256(old_target.read_bytes()).hexdigest(), sha256(new_target_path.read_bytes()).hexdigest())
        text = new_selection_proof(text) if section == "Selection" else new_open_rows_proof(text)
    with new.open("x") as output:
        output.write(text)
    pins.extend([old, new])

with (record / f"BOUND-FRONT-{part.upper()}-V1.sha256").open("x") as output:
    for path in pins:
        output.write(f"{sha256(path.read_bytes()).hexdigest()}  {path}\n")
