module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCell
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameDefinitions

/-! The stamp observer reconstructs the physical term from a caller
description holding the same binder list and exact numbered fields.
Only the reconstructed physical term is passed to the original least. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (emitNumbered labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (stampLeast)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrap statLambdaWrapGraph)

def stampDescriptorField (p : Program 1) : Program 3 := .composition p (fun _ : Fin 1 => frameSlot 0 2)

def stampWrappedTerm : Program 3 :=
  .composition statLambdaWrap ![stampDescriptorField cellHead,
    emitNumbered (stampDescriptorField cellTail) (frameSlot 1 2) (frameSlot 2 2) (frameSlot 3 2) (frameSlot 4 2)]

def stampWrappedLeast (L : Program 3) : Program 3 :=
  .composition L ![.projection 0,.projection 1,stampWrappedTerm]

def StatStampObserverIntro : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders ctx ty head stored stamp bs es q key : OTerm α),
    D B Γ (statLambdaWrapGraph q binders (labelOutput head stored stamp bs es)) →
    D B Γ (programGraph L (suc key) ![ctx,ty,q]) →
    D B Γ (stampLeast (stampWrappedLeast L) ctx ty (rawCons binders head) stored bs es stamp key)

def OpenStatStampObserver : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders ctx ty head stored stamp bs es key : OTerm α) (goal : Formula α),
    D B Γ (stampLeast (stampWrappedLeast L) ctx ty (rawCons binders head) stored bs es stamp key) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (statLambdaWrapGraph q (binders.relabel j)
        (labelOutput (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j))) →
      D B Δ (programGraph L (suc (key.relabel j)) ![ctx.relabel j,ty.relabel j,q]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStampObserverTargetsV2
