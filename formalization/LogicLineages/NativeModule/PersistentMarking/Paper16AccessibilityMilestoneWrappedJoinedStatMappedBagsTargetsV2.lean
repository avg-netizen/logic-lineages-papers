module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

/-! Both Stat partition equations survive the original canonical
address-slot programs at one physical context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

structure StatSlotMap (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α))
    (ctx src dst ks rs ads left right srcSlots dstSlots keptSlots removedSlots addedSlots leftSlots rightSlots : OTerm α) :
    Prop where
  source : D B Γ (graph2 (addressSlots L types) srcSlots src ctx)
  targetList : D B Γ (graph2 (addressSlots L types) dstSlots dst ctx)
  kept : D B Γ (graph2 (addressSlots L types) keptSlots ks ctx)
  removed : D B Γ (graph2 (addressSlots L types) removedSlots rs ctx)
  added : D B Γ (graph2 (addressSlots L types) addedSlots ads ctx)
  joinedSource : D B Γ (graph2 (addressSlots L types) leftSlots left ctx)
  joinedTarget : D B Γ (graph2 (addressSlots L types) rightSlots right ctx)

structure StatMappedPermutations (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (src dst kept removed added left right : OTerm α) : Prop where
  sourcePermutation : D B Γ (programGraph permutation (suc z) ![src,left])
  targetPermutation : D B Γ (programGraph permutation (suc z) ![dst,right])
  sourceAppend : D B Γ (appendGraph left kept removed)
  targetAppend : D B Γ (appendGraph right kept added)

def MapStatReplacementBags : Prop :=
  ∀ (L : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx base target kept removed added src dst ks rs ads left right
      srcSlots dstSlots keptSlots removedSlots addedSlots leftSlots rightSlots : OTerm α),
    PhysicalStatBagReads B Γ base target kept removed added src dst ks rs ads left right →
    PhysicalStatBags B Γ src dst rs left right →
    StatSlotMap L types B Γ ctx src dst ks rs ads left right
      srcSlots dstSlots keptSlots removedSlots addedSlots leftSlots rightSlots →
    StatMappedPermutations B Γ srcSlots dstSlots keptSlots removedSlots addedSlots leftSlots rightSlots

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2
