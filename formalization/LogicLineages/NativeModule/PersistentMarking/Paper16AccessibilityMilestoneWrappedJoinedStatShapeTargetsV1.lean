module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1

/-! Physical shape tests needed to open the original raw Stat partition
on the same tape as the two permutation tests. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)

def statPartitionHeader : Program 3 := .composition (header 0 3) ![frameSlot 0 1]

def rawStatShapeCheck : Program 3 :=
  conjunction (onRaw (header 5 5) 0) (conjunction (onRaw (header 4 2) 2)
    (conjunction physicalCopyLabel statPartitionHeader))

structure PhysicalStatShape (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added : OTerm α) : Prop where
  numbered : D B Γ (eqn q (labelOutput f ann (suc label) base extras))
  ordinary : D B Γ (eqn r (markInput g target))
  wrapper : D B Γ (eqn payload (rawCons (numeral 4) (packedBody [part])))
  fields : D B Γ (eqn part (rawCons (numeral 0) (packedBody [kept,removed,added])))

def OpenPhysicalStatShape : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r : OTerm α) (goal : Formula α),
    D B Γ (programGraph (guard 4 1) (suc z) ![q,payload,r]) →
    D B Γ (programGraph rawStatShapeCheck (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f ann label base extras g target part kept removed added : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      PhysicalStatShape B Δ (q.relabel j) (payload.relabel j) (r.relabel j)
        f ann label base extras g target part kept removed added →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def RawStatShapeCheckNumeric : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q payload r : Nat) (fields : List Nat),
    unpackNode payload = some (4,fields) →
    parts (fixed entries heads) q r 4 fields = true →
    evaluate rawStatShapeCheck (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
