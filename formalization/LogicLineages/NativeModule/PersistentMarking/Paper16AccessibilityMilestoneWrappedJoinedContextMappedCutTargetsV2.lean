module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1

/-! The original focused cut after the actual optional address maps. At
the chosen slot removal and insertion are singleton scalar lists. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusCutTargetsV2 (FocusScratchCut)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV1 (StatMappedPermutations)

def OpenMappedContextPart : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx seed source kept peeled address mappedSource mappedKept : OTerm α) (goal : Formula α),
    D B Γ (consGraph peeled seed kept) →
    D B Γ (programGraph permutation (suc z) ![source,peeled]) →
    D B Γ (programGraph (childAddress L types) (suc address) ![ctx,seed]) →
    D B Γ (programGraph (addressSlots L types) mappedSource ![source,ctx]) →
    D B Γ (programGraph (addressSlots L types) mappedKept ![kept,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (single joined : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph single (suc (address.relabel j)) z) →
      D B Δ (appendGraph joined (mappedKept.relabel j) single) →
      D B Δ (programGraph permutation (suc z) ![mappedSource.relabel j,joined]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenMappedContextCut : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx a b source target before after mappedSource mappedTarget : OTerm α) (goal : Formula α),
    D B Γ (FocusScratchCut a b source target) →
    D B Γ (programGraph (childAddress L types) (suc before) ![ctx,a]) →
    D B Γ (programGraph (childAddress L types) (suc after) ![ctx,b]) →
    D B Γ (programGraph (addressSlots L types) mappedSource ![source,ctx]) →
    D B Γ (programGraph (addressSlots L types) mappedTarget ![target,ctx]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (rawKept kept removed added left right : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (addressSlots L types) kept ![rawKept,ctx.relabel j]) →
      StatMappedPermutations B Δ (mappedSource.relabel j) (mappedTarget.relabel j)
        kept removed added left right →
      D B Δ (consGraph removed (suc (before.relabel j)) z) →
      D B Δ (consGraph added (suc (after.relabel j)) z) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextMappedCutTargetsV2
