module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1

/-! The pointwise FAbs matrix replay keeps the original ordered binder
append and the physical source and target output coordinates. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)

structure FAbsImageColumns (M : Program 3) (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (arg depth bs es liftedBs liftedEs fullEs nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs : OTerm α) : Prop where
  sourceBase : D B Γ (matrixColumnReport false M arg depth bs nextBs)
  sourceExtras : D B Γ (matrixColumnReport false M arg depth es nextEs)
  liftedBase : D B Γ (matrixColumnReport false M arg (suc depth) liftedBs nextLiftedBs)
  liftedExtras : D B Γ (matrixColumnReport false M arg (suc depth) liftedEs nextLiftedEs)
  wholeExtras : D B Γ (matrixColumnReport false M arg (suc depth) fullEs nextFullEs)

structure FAbsPhysicalImage (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton left right : OTerm α) : Prop where
  source : D B Γ (eqn left (labelOutput f (rawCons dom cod) (suc label) bs es))
  target : D B Γ (eqn right (fAbsLambdaTerm f dom cod label liftedBs fullEs))
  sourceParse : D B Γ (parserGraph (suc old) es)
  shiftBase : D B Γ (matrixColumnReport false matrixShiftBound (suc z) z bs liftedBs)
  shiftExtras : D B Γ (matrixColumnReport false matrixShiftBound (suc z) z es liftedEs)
  liftedParse : D B Γ (parserGraph (suc parsed) liftedEs)
  wholeParse : D B Γ (parserGraph (suc joined) fullEs)
  binder : D B Γ (consGraph singleton (boundTerm dom z) z)
  splice : D B Γ (appendGraph joined parsed singleton)

def OpenFAbsImageColumnsReplay : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth f dom cod label bs es liftedBs liftedEs fullEs parsed joined singleton left right
      nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs shiftedBs shiftedEs
      oldImage parsedImage joinedImage : OTerm α),
    let H := lexicalInstanceShift F Decl TV HV
    let M := boundInstance H
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z bs liftedBs) →
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z es liftedEs) →
    D B Γ (parserGraph (suc parsed) liftedEs) →
    D B Γ (parserGraph (suc joined) fullEs) →
    D B Γ (consGraph singleton (boundTerm dom z) z) →
    D B Γ (appendGraph joined parsed singleton) →
    D B Γ (matrixColumnReport true M arg depth (labelOutput f (rawCons dom cod) (suc label) bs es) left) →
    D B Γ (matrixColumnReport true M arg depth (fAbsLambdaTerm f dom cod label liftedBs fullEs) right) →
    FAbsImageColumns M B Γ arg depth bs es liftedBs liftedEs fullEs nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs →
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z nextBs shiftedBs) →
    D B Γ (matrixColumnReport false matrixShiftBound (suc z) z nextEs shiftedEs) →
    D B Γ (parserGraph (suc oldImage) nextEs) →
    D B Γ (parserGraph (suc parsedImage) nextLiftedEs) →
    D B Γ (parserGraph (suc joinedImage) nextFullEs) →
    FAbsPhysicalImage B Γ f dom cod label nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs
      oldImage parsedImage joinedImage singleton left right

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
