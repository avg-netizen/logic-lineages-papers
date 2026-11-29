module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftGapCompositionTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)

/-- The exact hit square needed by shift/singleton naturality. The actual H'
inserts the accepted argument at offset+binder; an additional physical shift
at binder agrees with H' at (offset+step)+binder. -/
def OpenLexicalShiftHitNaturality : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg offset step binder low twice high : OTerm α),
    let H := lexicalInstanceShift F Decl TV HV
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    D B Γ (programGraph H (suc low) ![arg,OrdinaryArithmetic.addTerm offset binder]) →
    D B Γ (programGraph matrixShiftValue (suc twice) ![step,binder,low]) →
    D B Γ (programGraph H (suc high) ![arg,OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) binder]) →
    D B Γ (eqn twice high)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityTargetsV1
