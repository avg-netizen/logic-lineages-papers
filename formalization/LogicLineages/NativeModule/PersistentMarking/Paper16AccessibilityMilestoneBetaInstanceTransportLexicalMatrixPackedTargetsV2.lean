module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

def OpenLexicalMatrixPacked : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3),
    OpenLexicalMatrixContextPush C →
    OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV) C G →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (tag arity : Nat) (fields : List (OTerm α)) (input depth src dst ty parsed out : OTerm α),
      let P := typedTermPrograms s F Decl DA R TV HV
      let raw := rawCons (numeral tag) (packedBody fields)
      (tag,arity) ∈ layout → fields.length = arity →
      D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
      D B Γ (matrixContextAt C input depth src dst) →
      D B Γ (parserGraph (suc parsed) dst) →
      D B Γ (lexicalReport P src raw ty) →
      D B Γ (matrixColumnReport true G input depth raw out) →
      D B Γ (lexicalReport P dst out ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedTargetsV2
