module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1

/-! A Stat-only calibrated leaf front retains the original numerical
leaf and exposes the actual physical shapes and ordered partition bags. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1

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
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (rawStatShapeCheck)

def statFrontLeaf (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 4 then conjunction (old tag) (conjunction rawStatShapeCheck rawStatBagsCheck)
  else old tag

def StatFrontLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    LeafFit rules old → LeafFit rules (statFrontLeaf old)

def OpenAuxStatFrontLeaf : Prop :=
  ∀ (old : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (leafAtAuxiliary (statFrontLeaf old) 4) ![q,payload,r]) →
    D B Γ (programGraph rawStatShapeCheck (suc z) ![q,payload,r]) ∧
      D B Γ (programGraph rawStatBagsCheck (suc z) ![q,payload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1
