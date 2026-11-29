module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInstalledWeakeningTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (OpenLexicalMatrixBoundPolicy)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)

def lexicalInstanceSyntax (F Decl TV HV : Program 1) : Program 1 :=
  unitAuxSyntax (zeroShiftSyntax (structuralSyntax (annType F Decl) TV HV) TV) TV

def lexicalInstanceShift (F Decl TV HV : Program 1) : Program 2 :=
  let V := lexicalInstanceSyntax F Decl TV HV
  shiftHitLiterals V (matrixShiftHit V)

def lexicalInstanceProgram (F Decl TV HV : Program 1) : Program 2 :=
  let V := lexicalInstanceSyntax F Decl TV HV
  matrixBetaAt V (matrixShiftHit V)

def OpenLexicalSingletonPolicy : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1),
    let P := typedTermPrograms s F Decl DA R TV HV
    OpenLexicalMatrixBoundPolicy P (singletonContext P) (boundInstance (lexicalInstanceShift F Decl TV HV))

def OpenLexicalInstalledSingletonTyped : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom arg raw ty parsed image : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (lexicalReport P ctx arg dom) →
    D B Γ (lexicalReport P (rawCons dom ctx) raw ty) →
    D B Γ (programGraph (lexicalInstanceProgram F Decl TV HV) (suc image) ![arg,raw]) →
    D B Γ (lexicalReport P ctx image ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
