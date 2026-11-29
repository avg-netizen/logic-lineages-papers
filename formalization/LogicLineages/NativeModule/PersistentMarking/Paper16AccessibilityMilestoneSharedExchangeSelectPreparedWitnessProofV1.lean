module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (congTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z zRelabel zSubst varBind)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTickShapeSyntaxProof (rawConsSubst)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessTargetsV1

theorem exact_SelectPreparedWitnessCongruence : SelectPreparedWitnessCongruence := by
  intro B α Γ p q held
  obtain ⟨eq⟩ := held
  let motive : OTerm (α ⊕ Fin 1) := rootWitnessTerm (.var (.inr 0))
  have derivation := congTerm motive eq
  exact ⟨by simpa only [motive,rootWitnessTerm,rawConsSubst,zSubst,varBind] using derivation⟩

theorem selectWitnessRename {α β : Type} (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) := by
  simp only [rootWitnessTerm,rawConsRename,zRelabel]

#print axioms exact_SelectPreparedWitnessCongruence
#print axioms selectWitnessRename

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
