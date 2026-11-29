module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)

/-- Reattach the exact child run to the same installed strict raw AST
using the child's own physical syntax and endpoint-window reports. -/
def OpenTypedStrictDualRawReattach : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    let F := fullLambdaFallback (headOther (typedConstructorFrames Ann))
    let A := coveredMemoWindow C s rawBase rawT V
    let Z := strictSealedWindow C s base T
    D B Γ (programGraph V (suc z) ![q]) → D B Γ (programGraph V (suc z) ![r]) →
    D B Γ (bit (ownRun P F) ![q,w,r]) →
    D B Γ (windowAt A ctx ty q) → D B Γ (windowAt A ctx ty r) →
    D B Γ (windowAt Z ctx ty q) → D B Γ (windowAt Z ctx ty r) →
    D B Γ (programGraph (typedStrictDualRaw C s leaf Ann rawBase base rawT V T) (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachTargetsV2
