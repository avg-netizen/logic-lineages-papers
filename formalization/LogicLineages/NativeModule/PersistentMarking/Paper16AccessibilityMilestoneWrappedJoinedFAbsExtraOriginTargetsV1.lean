module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOriginTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof

/-! Membership in the exact selected FAbs extra bag comes from the old extras
or the one newly appended argument. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1 (ExtraImageOrigin)

def FAbsExtraOriginFromMappedAppend : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old singleton joined oldSorted newSorted fresh : OTerm α),
    D B Γ (consGraph singleton fresh z) →
    D B Γ (appendGraph joined old singleton) →
    D B Γ (programGraph permutation (suc z) ![old,oldSorted]) →
    D B Γ (programGraph permutation (suc z) ![joined,newSorted]) →
    ExtraImageOrigin B Γ newSorted oldSorted fresh

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsExtraOriginTargetsV1
