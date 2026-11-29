module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneNamedLeafMemoTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)

/-- The original typed free raw term admits the selected joined window
at any actual parsed context. Its name is unrestricted by the context.
The same atom can therefore be retained outside a discharged binder. -/
def FreeWindowAtParsedContext : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T TV seedV seedM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty i parsed : OTerm α),
    let V := variableFrontSyntax TV seedV
    let M := namedMeasureBase seedM
    let base := finiteResultBase s (variableFrontWindow T seed)
    D B Γ (unary parser (suc parsed) ctx) →
    D B Γ (unary T (suc z) ty) →
    D B Γ (unary TV (suc z) ty) →
    D B Γ (memberGraph (typesTerm s α) ty) →
    D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty (namedTerm 0 ty i))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowTargetsV2
