module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaApplicationComputabilityProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralResidualProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicNeutralStepProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof

/-! The two atomic direct-step clauses on an actual installed raw extension,
and their contribution to the original neutral arithmetic. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (ApplicationOutput)
open NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof (InstalledNeutralInversion)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralNeutralResidualProof (Body Step)
open NumberedWindowInternalNeutralFactsTargets (Arithmetic D atom direct)
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)

def OpenWrappedAtomicSteps : Prop :=
  ∀ (i cv tv : Program 1) (raw wrapped : Program 5) (L : Program 3),
    let L' := guardedLeast L
    let data := Body i cv tv wrapped L'
    let hop := Step i cv tv wrapped L'
    RawFunctionExtension (guardedRaw raw) wrapped →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
      (D data c Γ (atom bottomSource x) →
       D data c Γ (direct data hop c x y) → D data c Γ ⊥) ∧
      (D data c Γ (atom freeSource x) →
       D data c Γ (direct data hop c x y) → D data c Γ (atom bottomSource y))

def OpenWrappedArithmetic : Prop :=
  ∀ (i cv tv : Program 1) (raw wrapped : Program 5) (L p : Program 3) (c : Nat),
    let L' := guardedLeast L
    let data := Body i cv tv wrapped L'
    let hop := Step i cv tv wrapped L'
    RawFunctionExtension (guardedRaw raw) wrapped →
    InstalledNeutralInversion data p hop c →
    ApplicationOutput data p neutralSource c →
    Arithmetic data p hop neutralSource bottomSource freeSource c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticTargetsV2
