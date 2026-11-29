module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1

/-! The actual positive focused child cannot be omitted by the optional
address map. Its observed mapped predecessor suffix is kept verbatim. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)

def OpenContextAddressCons : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx seed source kept value mappedSource mappedKept : OTerm α),
    D B Γ (consGraph source seed kept) →
    D B Γ (programGraph (childAddress L types) (suc value) ![ctx,seed]) →
    D B Γ (programGraph (addressSlots L types) mappedSource ![source,ctx]) →
    D B Γ (programGraph (addressSlots L types) mappedKept ![kept,ctx]) →
    D B Γ (consGraph mappedSource (suc value) mappedKept)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextAddressConsTargetsV1
