module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeavesTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenLexicalMatrixAtoms : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (G : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst parsed out : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (parserGraph (suc parsed) dst) →
    (∀ ty index,
      D B Γ (lexicalReport P src (namedTerm 0 ty index) ty) →
      D B Γ (matrixColumnReport true G input depth (namedTerm 0 ty index) out) →
      D B Γ (lexicalReport P dst out ty)) ∧
    (∀ ty,
      D B Γ (lexicalReport P src (typeLeafTerm ty) ty) →
      D B Γ (matrixColumnReport true G input depth (typeLeafTerm ty) out) →
      D B Γ (lexicalReport P dst out ty)) ∧
    (∀ tys,
      D B Γ (lexicalReport A src z tys) →
      D B Γ (matrixColumnReport false G input depth z out) →
      D B Γ (lexicalReport A dst out tys))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsTargetsV1
