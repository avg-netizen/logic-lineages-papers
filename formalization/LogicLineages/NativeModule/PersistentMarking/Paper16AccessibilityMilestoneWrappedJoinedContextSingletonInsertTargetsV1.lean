module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

/-! The original insertion scan for the one actual changed slot. The
one child path and its literal row bound retain their original reports. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2 (StatInsertList)

def OpenContextSingletonInsert : Prop :=
  ∀ (path : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (seed added mapped removed removedKeys src dst childCert rowCap : OTerm α),
    D B Γ (consGraph added seed z) →
    D B Γ (consGraph mapped dst z) →
    D B Γ (unary parser (suc removedKeys) removed) →
    D B Γ (memberGraph removedKeys src) →
    D B Γ (accepts path src childCert dst) →
    D B Γ (ltF (tripleTerm 4 dst src childCert) (suc rowCap)) →
    D B Γ (StatInsertList path added mapped removed rowCap)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertTargetsV1
