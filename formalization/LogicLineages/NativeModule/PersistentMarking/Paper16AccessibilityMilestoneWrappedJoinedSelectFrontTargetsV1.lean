module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1

/-! Add the two calibrated original-raw Select checks before applying the
existing auxiliary, label, abstraction, head, and beta fronts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1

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
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)

def selectFrontLeaf (Ann : Program 1) (K : List Ty) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 2 then conjunction (old tag) (conjunction rawSelectLookupCheck (rawSelectPrefixMask Ann K))
  else old tag

def SelectFrontLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (Ann : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    AnnotationTypeFit Ann → LeafFit rules old → LeafFit rules (selectFrontLeaf Ann K old)

def OpenAuxSelectFrontLeaf : Prop :=
  ∀ (Ann : Program 1) (K : List Ty) (old : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (leafAtAuxiliary (selectFrontLeaf Ann K old) 2) ![q,payload,r]) →
    D B Γ (programGraph rawSelectLookupCheck (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph (rawSelectPrefixMask Ann K) (suc z) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1
