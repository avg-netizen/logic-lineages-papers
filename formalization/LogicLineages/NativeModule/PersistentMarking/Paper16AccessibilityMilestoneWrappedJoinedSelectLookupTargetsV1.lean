module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1

/-! Exact physical source and indexed argument readout for the original
Select certificate. The numeric fact calibrates the new check on raw tapes.
The object statement exposes the actual lookup and the existing selectedSeed
without deciding any parent's type or asserting a canonical application. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursion (lookup)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectedSeed)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)

def rawSelectDecodeSide (slot : Nat) : Program 3 :=
  .composition parsedPayload ![frameSlot slot 0]

def rawSelectDecoded : Program 3 :=
  branch (frameSlot 0 1) (rawSelectDecodeSide 3) (rawSelectDecodeSide 4)

def rawSelectSeed : Program 3 := .composition lookup ![frameSlot 1 1,rawSelectDecoded]

def rawSelectMember : Program 3 := .composition scratchMember ![rawSelectDecoded,rawSelectSeed]

def rawSelectLookupCheck : Program 3 :=
  conjunction (onRaw (header 5 5) 0) (conjunction physicalCopyLabel rawSelectMember)

structure SelectLookupReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx ty q w r payload f ann label bs es flag index domains code selected : OTerm α)
    (extra : Bool) : Prop where
  numbered : D B Γ (eqn q (labelOutput f ann (suc label) bs es))
  payloadFields : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains])))
  flagValue : if extra then (∃ k : OTerm α, D B Γ (eqn flag (suc k))) else D B Γ (eqn flag z)
  parsed : D B Γ (unary parsedPayload code (if extra then es else bs))
  lookup : D B Γ (programGraph lookup selected ![index,code])
  member : D B Γ (memberGraph code selected)
  seed : D B Γ (programGraph selectedSeed selected ![ctx,ty,q,w,r])

def OpenPhysicalSelectLookup : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload : OTerm α) (goal : Formula α),
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 2 3)
      (suc z) ![q,payload,r]) →
    D B Γ (programGraph rawSelectLookupCheck (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f ann label bs es flag index domains code selected : OTerm β) (extra : Bool),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      SelectLookupReports B Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j)
        (r.relabel j) (payload.relabel j) f ann label bs es flag index domains code selected extra →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def RawSelectLookupCheckNumeric : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q payload r : Nat) (fields : List Nat),
    unpackNode payload = some (2,fields) →
    parts (fixed entries heads) q r 2 fields = true →
    evaluate rawSelectLookupCheck (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
