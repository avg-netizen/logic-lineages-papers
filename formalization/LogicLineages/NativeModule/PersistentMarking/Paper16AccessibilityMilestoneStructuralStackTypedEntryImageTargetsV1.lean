module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedMatrixPolicyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledWeakeningTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFiniteScalarGuardProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressThinDefinitions

/-! Every actually addressed frame argument has its original type after weakening under the retained binders. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedEntryImageTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (OpenLexicalTypedMatrix)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledWeakeningTargetsV1 (OpenLexicalInstalledWeakening)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (coherentWindow)
open Paper16AccessibilityMilestoneStructuralStackTypedMatrixPolicyTargetsV1 (TypedStackEntryImage)

def SelectedTypedStackEntryImage : Prop :=
  OpenLexicalTypedMatrix → OpenLexicalInstalledWeakening →
  ∀ (s : Settings) (F Decl DA R HV TV M cv : Program 1) (old : Program 2)
    (L : Program 3) (codes : List Nat),
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let Q := coherentWindow s P old V TV M
    let i := finiteScalar (addressScalar cv TV Q L) codes
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    HeaderedSyntaxLeaf Va → TypedStackEntryImage P i H

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedEntryImageTargetsV1
