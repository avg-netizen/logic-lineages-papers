module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1

/-- The physical FAbs output append inserts exactly the new bound
variable after the shifted extras, as witnessed by actual parser and
scratch append reports. -/
def FAbsRawAppend : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r dom shifted extra : OTerm α)
    (goal : Formula α),
    D B Γ (programGraph fAbsDomain dom ![q,w,r]) →
    D B Γ (programGraph fAbsShiftedExtras shifted ![q,w,r]) →
    D B Γ (programGraph fAbsExtras extra ![q,w,r]) →
    D B Γ (bit (nonzeroBit fAbsParsedExtras) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old singleton joined : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc old) (shifted.relabel j)) →
      D B Δ (consGraph singleton (namedTerm 1 (dom.relabel j) z) z) →
      D B Δ (appendGraph joined old singleton) →
      D B Δ (parserGraph (suc joined) (extra.relabel j)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendTargetsV1
