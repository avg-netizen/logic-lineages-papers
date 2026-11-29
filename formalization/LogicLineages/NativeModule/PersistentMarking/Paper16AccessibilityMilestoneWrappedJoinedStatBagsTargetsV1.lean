module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

/-! The physical partition mask uses both of the original replacement-list
permutations and checks the actual removed list for nonemptiness. Its
elimination retains every physical decode and append report. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)

def statPartitionField (i : Fin 3) : Program 3 :=
  .composition (field i.val) ![frameSlot 0 1]

def statPartitionList (i : Fin 3) : Program 3 :=
  .composition parsedPayload ![statPartitionField i]

def statSourceList : Program 3 := .composition parsedPayload ![frameSlot 3 0]

def statTargetList : Program 3 := .composition parsedPayload ![frameSlot 1 2]

def statPartitionAppend (i : Fin 3) : Program 3 :=
  .composition append ![statPartitionList 0,statPartitionList i]

def statSourcePermutation : Program 3 :=
  .composition permutation ![statSourceList,statPartitionAppend 1]

def statTargetPermutation : Program 3 :=
  .composition permutation ![statTargetList,statPartitionAppend 2]

def statRemovedNonempty : Program 3 :=
  .composition ltTest ![constantZero 3,statPartitionList 1]

def rawStatBagsCheck : Program 3 :=
  conjunction statSourcePermutation (conjunction statTargetPermutation statRemovedNonempty)

structure PhysicalStatBagReads (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (base target kept removed added src dst ks rs ads left right : OTerm α) : Prop where
  source : D B Γ (unary parsedPayload src base)
  targetList : D B Γ (unary parsedPayload dst target)
  keptList : D B Γ (unary parsedPayload ks kept)
  removedList : D B Γ (unary parsedPayload rs removed)
  addedList : D B Γ (unary parsedPayload ads added)
  leftAppend : D B Γ (appendGraph left ks rs)
  rightAppend : D B Γ (appendGraph right ks ads)

structure PhysicalStatBags (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (src dst removed left right : OTerm α) : Prop where
  sourcePermutation : D B Γ (programGraph permutation (suc z) ![src,left])
  targetPermutation : D B Γ (programGraph permutation (suc z) ![dst,right])
  nonemptyRemoval : D B Γ (ltF z removed)

def OpenPhysicalStatBags : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added
      src dst ks rs ads left right : OTerm α),
    D B Γ (eqn q (labelOutput f ann (suc label) base extras)) →
    D B Γ (eqn r (markInput g target)) →
    D B Γ (eqn payload (rawCons (numeral 4) (packedBody [part]))) →
    D B Γ (eqn part (rawCons (numeral 0) (packedBody [kept,removed,added]))) →
    PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
    D B Γ (programGraph rawStatBagsCheck (suc z) ![q,payload,r]) →
    PhysicalStatBags B Γ src dst rs left right

def RawStatBagsCheckNumeric : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (q payload r : Nat) (fields : List Nat),
    unpackNode payload = some (4,fields) →
    parts (fixed entries heads) q r 4 fields = true →
    evaluate rawStatBagsCheck (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
