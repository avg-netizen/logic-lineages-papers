module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledSingletonProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1
  (singletonContext singletonTail)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1 (exact_MatchedDropContextPush)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextProofV1
  (exact_OpenLexicalSingletonContextIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
  (exact_OpenLexicalSingletonPolicy exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixProofV1 (exact_OpenLexicalTypedMatrix)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1 (exact_OpenLexicalMatrixPoint)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (OpenLexicalTypedMatrix lexicalMatrixAt matrixContextAt OpenLexicalMatrixBoundPolicy)

attribute [local irreducible] programGraph

private theorem singletonImage (matrix : OpenLexicalTypedMatrix) (s : Settings)
    (F Decl DA R TV HV : Program 1) (G : Program 3)
    (policy : OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV)
      (singletonContext (typedTermPrograms s F Decl DA R TV HV)) G)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom arg raw ty parsed image : OTerm α)
    (parser : D B Γ (parserGraph (suc parsed) ctx))
    (typedArg : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) ctx arg dom))
    (typedRaw : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) (rawCons dom ctx) raw ty))
    (physical : D B Γ (matrixColumnReport true G arg z raw image)) :
    D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) ctx image ty) := by
  let P := typedTermPrograms s F Decl DA R TV HV
  let C := singletonContext P
  have relation : D B Γ (matrixContextAt C arg z (rawCons dom ctx) ctx) :=
    exact_OpenLexicalSingletonContextIntro P B α Γ arg dom ctx typedArg
  have rows : D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw) :=
    matrix s F Decl DA R TV HV C G (exact_MatchedDropContextPush (singletonTail P))
      policy B α Γ raw
  exact exact_OpenLexicalMatrixPoint s F Decl DA R TV HV C G true B α Γ raw arg z
    (rawCons dom ctx) ctx ty parsed image rows relation parser typedRaw physical

theorem exact_OpenLexicalInstalledSingletonTyped : OpenLexicalInstalledSingletonTyped := by
  intro s F Decl DA R TV HV B α Γ ctx dom arg raw ty parsed image P
    parser typedArg typedRaw observed
  let V := lexicalInstanceSyntax F Decl TV HV
  let H := lexicalInstanceShift F Decl TV HV
  let G := boundInstance H
  have evaluated : D B Γ (programGraph (singletonMatrixValue G) (suc image) ![arg,z,raw]) :=
    exact_OpenInstalledMatrixPositive V (matrixShiftHit V)
      (exact_LexicalInstanceHeaders F Decl TV HV) B α Γ arg raw image observed
  have physical : D B Γ (matrixColumnReport true G arg z raw image) := by
    simpa only [matrixColumnReport,if_true] using evaluated
  exact singletonImage exact_OpenLexicalTypedMatrix s F Decl DA R TV HV G
    (exact_OpenLexicalSingletonPolicy s F Decl DA R TV HV) B α Γ ctx dom arg raw ty parsed image
    parser typedArg typedRaw physical

#print axioms exact_OpenLexicalInstalledSingletonTyped

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledSingletonProofV1
