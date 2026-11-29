module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowStatAlgorithm

/-! Literal transparent checks for the two original Stat replacement
atoms and a matched lambda step on the pair's physical heads. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowStatAlgorithm (markHere peelStep)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)

def statEndpointEqual (i j : Nat) : Program 2 :=
  .composition equalityTest ![atEndpoint (field i) 0,atEndpoint (field j) 1]

def statAtomicOrdinary (Decl : Program 1) : Program 2 :=
  conjunction (atEndpoint (header 4 2) 0) (conjunction (atEndpoint (header 5 5) 1)
    (conjunction (statEndpointEqual 0 0)
      (conjunction (.composition equalityTest
        ![atEndpoint (applyUnary Decl (field 0)) 0,atEndpoint (field 1) 1])
        (conjunction (statEndpointEqual 1 3)
          (.composition equalityTest ![atEndpoint (field 4) 1,constantZero 2])))))

def statAtomicNumbered : Program 2 :=
  conjunction (atEndpoint (header 5 5) 0) (conjunction (atEndpoint (header 5 5) 1)
    (conjunction (statEndpointEqual 0 0) (conjunction (statEndpointEqual 1 1)
      (conjunction (.composition ltTest ![atEndpoint (field 2) 1,atEndpoint (field 2) 0])
        (conjunction (statEndpointEqual 3 3) (statEndpointEqual 4 4))))))

def statMatchingLambda : Program 2 :=
  conjunction (atEndpoint (header 2 2) 0)
    (conjunction (atEndpoint (header 2 2) 1) (statEndpointEqual 0 0))

def StatAtomicOrdinaryFields : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f bs g ty stamp target extra : OTerm α),
    D B Γ (Accepted (statAtomicOrdinary Decl) (markInput f bs) (labelOutput g ty stamp target extra)) →
    D B Γ (eqn f g) ∧ D B Γ (unary Decl ty f) ∧ D B Γ (eqn bs target) ∧ D B Γ (eqn extra z)

def StatAtomicNumberedFields : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f ty high bs es g written low target extra : OTerm α),
    D B Γ (Accepted statAtomicNumbered (labelOutput f ty high bs es) (labelOutput g written low target extra)) →
    D B Γ (eqn f g) ∧ D B Γ (eqn ty written) ∧ D B Γ (ltF low high) ∧
      D B Γ (eqn bs target) ∧ D B Γ (eqn es extra)

def StatAtomicNumeric : Prop :=
  ∀ (Decl : Program 1), DeclarationTypeFit Decl → ∀ (q r : Nat),
    (evaluate (statAtomicOrdinary Decl) (q ::ᵥ r ::ᵥ nil) == 1 ||
      evaluate statAtomicNumbered (q ::ᵥ r ::ᵥ nil) == 1) = markHere (q,r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
