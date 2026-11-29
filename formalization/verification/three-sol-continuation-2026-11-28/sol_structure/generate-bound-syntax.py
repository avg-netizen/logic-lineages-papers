"""Use the original named-leaf memo proof at the explicit bound header."""

from hashlib import sha256
from pathlib import Path

folder = Path("LogicLineages/NativeModule/PersistentMarking")
records = Path("verification/three-sol-continuation-2026-11-28/sol_structure")
prefix = "Paper16AccessibilityMilestoneStructuralStackBoundSyntax"
module = "LogicLineages.NativeModule.PersistentMarking."
previous = (folder / "Paper16AccessibilityMilestoneNamedLeafMemoProofV2.lean").read_text()
target = folder / f"{prefix}TargetsV1.lean"
digest = sha256(target.read_bytes()).hexdigest()

imports = [line for line in previous.splitlines() if line.startswith("import ")]
imports.extend([
    "import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof",
    "import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderAnyIntroProof",
    "import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof",
    "import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof",
    "import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof",
])
body = previous[previous.index("open FirstOrder"):previous.index("/-! Covered memo window. -/")]
body = body.replace("open Paper16AccessibilityMilestoneNamedLeafMemoTargetsV2", f"open {prefix}TargetsV1")
body = body.replace("open NumberedWindowInternalCoverSelectedValidityTargets (header)",
    "open NumberedWindowInternalCoverSelectedValidityTargets (header headerAny layout selectedValidity)")
body = body.replace("open NumberedWindowInternalSparsePathEnvelope (field)",
    "open NumberedWindowInternalSparsePathEnvelope (run field)")
body = body.replace("open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof\n  (unaryRename rawConsRename packedBodyRename)",
    "open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof\n  (unaryRename rawConsRename packedBodyRename makeUnary)")
body = body.replace("namedTerm 0", "namedTerm 1")
body = body.replace("namedPrior false", "namedPrior true")
body = body.replace("exact_OpenCoverNamedLeafMeasureDispatch false", "exact_OpenCoverNamedLeafMeasureDispatch true")
body = body.replace("exact_OpenSelectedGrammarNamedLeafScratch false", "exact_OpenSelectedGrammarNamedLeafScratch true")
for old, new in (("NamedLeafUnitSyntax", "BoundUnitSyntax"), ("NamedLeafChosenMeasure", "BoundChosenMeasure"), ("NamedLeafOwnCover", "BoundOwnCover")):
    body = body.replace(old, new)
body = body.replace("free-variable leaf", "bound-variable leaf")
old_pair = """  have pairReport : Nonempty (Derivation body Γ (programGraph namedMeasurePair p ![raw])) :=
    successorBranchElim (header 0 2) (branch (header 1 2) M namedMeasurePair)
      namedMeasurePair p z ![raw] reports.2.2.2.1 actual"""
new_pair = """  have afterFree := zeroBranchElim (header 0 2) (branch (header 1 2) M namedMeasurePair)
    namedMeasurePair p ![raw] (reports.2.2.2.2.2 rfl) actual
  have pairReport : Nonempty (Derivation body Γ (programGraph namedMeasurePair p ![raw])) :=
    successorBranchElim (header 1 2) M namedMeasurePair p z ![raw] reports.2.2.2.1 afterFree"""
assert body.count(old_pair) == 1
body = body.replace(old_pair, new_pair)
more_opens = """open List.Vector
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowSyntaxAlgorithm (syntaxBits termParts table)
open NumberedWindowInternalCoverHeaderAnyIntroProof (actualHeaderAnyIntro)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenBoundRead exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
  (exact_LiteralBoundShapeBit exact_LiteralBoundShape exact_LiteralBoundFields)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax variableCheck)

"""
body = body.replace("attribute [local irreducible] programGraph", more_opens + "attribute [local irreducible] programGraph")
other = """
private theorem boundTermBit {raw ty i : Nat} (read : unpackNode raw = some (1,[ty,i])) :
    (syntaxBits raw).1 = typeBit ty := by
  change (unpackNode raw).any (fun p => termParts
    (fun q => ((table raw).getD q (false, false)).1)
    (fun a => ((table raw).getD a (false, false)).2) p.1 p.2) = typeBit ty
  rw [read]
  rfl

theorem exact_BoundSyntaxCalibrated : BoundSyntaxCalibrated := by
  intro TV V typeFit oldFit q
  change evaluate (branch boundShape V (variableCheck TV)) (q ::ᵥ nil) = (syntaxBits q).1.toNat
  rw [evalBranch]
  rcases exact_LiteralBoundShapeBit q with zero | one
  · change evaluate boundShape (q ::ᵥ nil) = 0 at zero
    rw [if_pos zero]
    exact oldFit q
  · obtain ⟨ty,i,read⟩ := (exact_LiteralBoundShape q).mp one
    change evaluate boundShape (q ::ᵥ nil) = 1 at one
    rw [one,if_neg (by decide)]
    change run (variableCheck TV) q = (syntaxBits q).1.toNat
    rw [variableCheck,applyValue,(exact_LiteralBoundFields q ty i read).1,typeFit ty,boundTermBit read]

theorem exact_InstalledBoundSyntax : InstalledBoundSyntax := by
  intro TV V B α Γ ty i wellTyped
  let raw := namedTerm 1 ty i
  let shape := exact_OpenBoundRead (B := B) (Γ := Γ) ty i
  have checked : Nonempty (Derivation B Γ (unary (variableCheck TV) (suc z) raw)) :=
    makeUnary TV (field 0) (suc z) raw ty wellTyped shape.2.1
  have chosen : Nonempty (Derivation B Γ (unary (boundSyntax TV V) (suc z) raw)) :=
    successorBranchIntro boundShape V (variableCheck TV) (suc z) z ![raw] shape.1 checked
  have headered : Nonempty (Derivation B Γ (unary (headerAny layout) (suc z) raw)) :=
    actualHeaderAnyIntro layout 1 2 raw (by simp [layout]) shape.1
  have named : Nonempty (Derivation B Γ (unary (selectedValidity (boundSyntax TV V)) (suc z) raw)) :=
    conjunctionAccept (boundSyntax TV V) (headerAny layout) ![raw] chosen headered
  have notFree : Nonempty (Derivation B Γ (unary (header 0 2) z raw)) :=
    exact_OpenLiteralOtherTag 0 1 2 [ty,i] (by decide)
  exact zeroBranchIntro (header 0 2) (selectedValidity (boundSyntax TV V)) (variableCheck TV)
    (suc z) ![raw] notFree named

#print axioms exact_BoundSyntaxCalibrated
#print axioms exact_InstalledBoundSyntax
#print axioms exact_BoundUnitSyntax
#print axioms exact_BoundChosenMeasure
#print axioms exact_BoundOwnCover
"""
text = (
    f"module\n\npublic import {module}{prefix}TargetsV1\n"
    + "\n".join(imports)
    + f'\n\n/-! Original bound leaf proofs at target SHA-256 `{digest}`. -/\n'
    + f"\npublic section\n\nnamespace LogicLineages.PersistentMarking.{prefix}ProofV1\n\n"
    + body + other + f"\nend LogicLineages.PersistentMarking.{prefix}ProofV1\n"
)
proof = folder / f"{prefix}ProofV1.lean"
with proof.open("x") as out:
    out.write(text)
with (records / "STACK-BOUND-SYNTAX-PROOF-V1.sha256").open("x") as out:
    for path in (Path(__file__), proof):
        out.write(f"{sha256(path.read_bytes()).hexdigest()}  {path}\n")
