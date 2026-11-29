module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchNumericProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawShapeProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions

/-! A transparent original bottom rule for every literal source. Source
and target syntax, the exact original annotation, strict inequality and
the original zero-field certificate all remain checked on the same tape.
This is an explicit AST successor, not a numeric identification of A.raw. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRootDispatchAlgorithm (fixed)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt compareNumbers)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open SourceComputabilityFormulaSupportProof (numeral)

def bottomPayload {α : Type} : OTerm α := rawCons (numeral 7) z

def bottomOutput (Ann : Program 1) : Program 3 :=
  consOf (literal 3 3) (consOf (onRaw Ann 0) (zeroAt 3))

def bottomDifferent : Program 3 :=
  branch (.composition compareNumbers ![.projection 0,.projection 2]) (literal 3 1) (constantZero 3)

def bottomLeaf (V Ann : Program 1) : Program 3 :=
  conjunction (guard 7 0) (conjunction (onRaw V 0) (conjunction (onRaw V 2)
    (conjunction bottomDifferent (.composition compareNumbers ![.projection 2,bottomOutput Ann]))))

def bottomFront (V Ann : Program 1) (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 7 then bottomLeaf V Ann else old tag

def BottomFrontFit : Prop :=
  ∀ (V Ann : Program 1), ActualRawSyntax V → AnnotationTypeFit Ann →
    ∀ (entries : Entries) (heads : List Nat) (old : Nat → Program 3),
      LeafFit (fixed entries heads) old → LeafFit (fixed entries heads) (bottomFront V Ann old)

def BottomFrontOpen : Prop :=
  ∀ (V Ann : Program 1) (old : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q ty : OTerm α),
    D B Γ (unary V (suc z) q) → D B Γ (unary V (suc z) (bottomTerm ty)) →
    D B Γ (unary Ann ty q) → D B Γ (eqn q (bottomTerm ty)).not →
    D B Γ (bit (bottomFront V Ann old 7) ![q,bottomPayload,bottomTerm ty])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3
