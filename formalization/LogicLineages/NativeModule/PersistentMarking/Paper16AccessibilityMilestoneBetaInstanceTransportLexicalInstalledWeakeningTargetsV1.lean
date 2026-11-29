module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledWeakeningTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (OpenLexicalTypedMatrix OpenLexicalMatrixBoundPolicy)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2 (shiftContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftHit)

def OpenLexicalMatrixShiftPolicy : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1),
    OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV) shiftContext matrixShiftBound

def OpenLexicalInstalledWeakening : Prop :=
  OpenLexicalTypedMatrix →
  ∀ (s : Settings) (F Decl DA R TV HV Va : Program 1), HeaderedSyntaxLeaf Va →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount src dst raw ty parsed image : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P src raw ty) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (programGraph dropContext src ![amount,dst]) →
    D B Γ (unary Va (suc z) raw) →
    D B Γ (programGraph (shiftHitLiterals Va (matrixShiftHit Va)) (suc image) ![raw,amount]) →
    D B Γ (lexicalReport P dst image ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledWeakeningTargetsV1
