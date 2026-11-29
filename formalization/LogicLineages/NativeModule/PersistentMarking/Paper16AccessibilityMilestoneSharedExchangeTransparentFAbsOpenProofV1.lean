module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen target SHA-256 `9d6843a107a596476c1dd967b2862fde8753d659a45284d49b1c2abb99336909`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsLiteral)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1

theorem exact_OpenTransparentFAbsLeaf : OpenTransparentFAbsLeaf := by
  intro V old B α Γ q payload r xs good source target proof
  exact conjunctionAccept (guard 5 0) (conjunction (onRaw V 0) (conjunction (onRaw V 2) fAbsLiteral)) xs good
    (conjunctionAccept (onRaw V 0) (conjunction (onRaw V 2) fAbsLiteral) xs
      (onTape V 0 (suc z) xs source)
      (conjunctionAccept (onRaw V 2) fAbsLiteral xs (onTape V 2 (suc z) xs target) proof))

#print axioms exact_OpenTransparentFAbsLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsOpenProofV1
