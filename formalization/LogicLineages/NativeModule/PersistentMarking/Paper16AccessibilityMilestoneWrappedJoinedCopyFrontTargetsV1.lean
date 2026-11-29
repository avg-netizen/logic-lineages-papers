module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1

/-! Add the two calibrated original-raw Copy checks before applying the
existing auxiliary, label, abstraction, head, and beta fronts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (physicalCopyRankMask)

def copyFrontLeaf (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 3 then conjunction (old tag) (conjunction physicalCopyCheck (physicalCopyRankMask S K))
  else old tag

def CopyFrontLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    LeafFit rules old → LeafFit rules (copyFrontLeaf S K old)

def OpenAuxCopyFrontLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (leafAtAuxiliary (copyFrontLeaf S K old) 3) ![q,payload,r]) →
    D B Γ (programGraph physicalCopyCheck (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph (physicalCopyRankMask S K) (suc z) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1
