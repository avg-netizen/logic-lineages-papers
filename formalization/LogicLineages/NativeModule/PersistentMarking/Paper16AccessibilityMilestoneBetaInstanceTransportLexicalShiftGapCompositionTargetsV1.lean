module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftGapCompositionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)

/-- Physical shift composition at the actual accepted lexical source. The
zero-shift report is supplied by the actual guard rather than assumed. -/
def OpenLexicalShiftGapComposition : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw amount step gap raised twice expected : OTerm α),
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) raw) →
    D B Γ (ltF gap (suc amount)) →
    D B Γ (programGraph matrixShiftValue (suc raised) ![amount,z,raw]) →
    D B Γ (programGraph matrixShiftValue (suc twice) ![step,gap,raised]) →
    D B Γ (programGraph matrixShiftValue (suc expected) ![OrdinaryArithmetic.addTerm amount step,z,raw]) →
    D B Γ (eqn twice expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftGapCompositionTargetsV1
