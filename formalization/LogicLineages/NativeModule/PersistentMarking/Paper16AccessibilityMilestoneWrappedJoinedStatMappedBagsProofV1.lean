module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1

/-! Frozen target SHA-256 73b39acc73334ebe9708dd904354f63d24b2920d85b233a38886ee51026515ec. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedAddressPermutationProofV1 (exact_AddressSlotsRespectsPermutation)
open Paper16AccessibilityMilestoneWrappedJoinedStatAddressAppendProofV1 (exact_AddressSlotsCommuteAppend)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2

attribute [local irreducible] programGraph

private theorem permTape {α : Type} (a b : OTerm α) :
    graph2 permutation (suc z) a b = programGraph permutation (suc z) ![a,b] := by
  change programGraph permutation (suc z) (Fin.cons a (Fin.cons b Fin.elim0)) = _
  congr 1

theorem exact_MapStatReplacementBags : MapStatReplacementBags := by
  intro L types B α Γ ctx base target kept removed added src dst ks rs ads left right srcSlots dstSlots
    keptSlots removedSlots addedSlots leftSlots rightSlots raw lists maps
  have first := exact_AddressSlotsRespectsPermutation L types B α Γ src left ctx srcSlots leftSlots
    (andI (by simpa only [permTape] using lists.sourcePermutation) (andI maps.source maps.joinedSource))
  have second := exact_AddressSlotsRespectsPermutation L types B α Γ dst right ctx dstSlots rightSlots
    (andI (by simpa only [permTape] using lists.targetPermutation) (andI maps.targetList maps.joinedTarget))
  have leftApp := exact_AddressSlotsCommuteAppend L types B α Γ ks rs ctx left keptSlots removedSlots leftSlots
    raw.leftAppend maps.kept maps.removed maps.joinedSource
  have rightApp := exact_AddressSlotsCommuteAppend L types B α Γ ks ads ctx right keptSlots addedSlots rightSlots
    raw.rightAppend maps.kept maps.added maps.joinedTarget
  exact ⟨first,second,leftApp,rightApp⟩

#print axioms exact_MapStatReplacementBags

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsProofV1
