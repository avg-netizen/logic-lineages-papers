module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! The one added physical FAbs argument maps to its exact selected address. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots childAddress)

def OpenFAbsMapSingleton : Prop :=
  ∀ (G : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty arg least inserted : OTerm α),
    let fresh := addressTerm ctx ty least
    let mapped := rawCons fresh z
    D B Γ (consGraph inserted arg z) →
    D B Γ (programGraph (childAddress G types) fresh ![ctx,arg]) →
    D B Γ (programGraph (addressSlots G types) mapped ![inserted,ctx]) ∧
      D B Γ (consGraph mapped fresh z)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV1
