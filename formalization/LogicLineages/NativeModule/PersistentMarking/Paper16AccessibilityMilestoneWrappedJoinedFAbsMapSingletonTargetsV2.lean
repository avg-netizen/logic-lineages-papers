module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressSlotsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! The one added physical FAbs argument maps to its exact selected address. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV2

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
    (ctx ty arg least inserted : OTerm α) (goal : Formula α),
    let fresh := addressTerm ctx ty least
    D B Γ (consGraph inserted arg z) →
    D B Γ (programGraph (childAddress G types) fresh ![ctx,arg]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mapped : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph (addressSlots G types) mapped ![inserted.relabel j,ctx.relabel j]) →
      D B Δ (consGraph mapped (fresh.relabel j) z) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV2
