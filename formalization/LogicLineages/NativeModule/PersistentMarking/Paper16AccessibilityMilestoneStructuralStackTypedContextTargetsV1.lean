module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveCalibrationTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions

/-! An actual typed context guard with a lexical cons law. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursion (listRec)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)

def contextTypeStep (TV : Program 1) : Program 2 :=
  conjunction (.composition TV (fun _ : Fin 1 => .projection 0)) (.projection 1)

def contextTypeFold (TV : Program 1) : Program 1 :=
  listRec (constantOne 0) (contextTypeStep TV)

def parsedPredecessor : Program 1 := applyUnary predecessor parser

def typedContextGuard (TV : Program 1) : Program 1 :=
  branch parser (constantZero 1) (applyUnary (contextTypeFold TV) parsedPredecessor)

def TypedContextGuardCalibrated : Prop :=
  ∀ TV : Program 1, ActualTypeGuard TV → ActualContextGuard (typedContextGuard TV)

def TypedContextGuardPush : Prop :=
  ∀ (TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder ctx : OTerm α),
    Nonempty (Derivation B Γ (unary TV (suc z) binder)) →
    Nonempty (Derivation B Γ (unary (typedContextGuard TV) (suc z) ctx)) →
    Nonempty (Derivation B Γ (unary (typedContextGuard TV) (suc z) (rawCons binder ctx)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
