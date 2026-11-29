module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLiteralTupleTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2

/-! A single non-auxiliary memo edge under the actual admitted frame matrix.
The destination reports refer to the two matrix results in the same joined
window and to the same recursive memo as the source edge. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackMatrixSeed)

def OpenStructuralNonAuxFrameImageEdge : Prop :=
  ∀ (s : Settings) (base : Program 2) (F Decl T V TV HV fallback : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst ty a b left right measure : OTerm α),
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let Pex := lexicalExchangePrograms s F Decl TV HV (stackMatrixBound H)
    let X := structuralExchangeProgram Pex
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let E := recursiveTypedMemo (joinedBiAuxBase s X base T V TV baseM)
    D B Γ (acceptEdge E src ty a b) →
    D B Γ (unary termShape z a) →
    G B Γ (stackMatrixSeed H) (suc left) ![input,depth,a] →
    G B Γ (stackMatrixSeed H) (suc right) ![input,depth,b] →
    D B Γ (ltF z (pairTerm left right)) → D B Γ (ltF z (pairTerm right left)) →
    D B Γ (unary termShape z left) →
    D B Γ (unary (imageSyntax Pex true) (suc z) left) →
    D B Γ (unary (imageSyntax Pex true) (suc z) right) →
    D B Γ (unary Va (suc z) left) → D B Γ (unary Va (suc z) right) →
    D B Γ (unary (chosenMeasure baseM) measure left) →
    D B Γ (windowAt Q dst ty left) → D B Γ (windowAt Q dst ty right) →
    D B Γ (eqn left right ⊔ acceptEdge E dst ty left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameImageTargetsV1
