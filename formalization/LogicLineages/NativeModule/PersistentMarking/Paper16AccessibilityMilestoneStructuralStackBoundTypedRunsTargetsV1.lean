module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundCursorTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Actual simultaneous bound output for each typed cursor branch. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalEqualityTest (subtract)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)

def binderDepth {α : Type} (positive : Bool) (pred : OTerm α) : OTerm α :=
  if positive then suc pred else z

def residualIndex {α : Type} (positive : Bool) (pred excess : OTerm α) : OTerm α :=
  if positive then OrdinaryArithmetic.addTerm (suc pred) excess else excess

def BoundExhaustedRun : Prop :=
  ∀ (H : Program 2) (positive : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries pred ty index count excess : OTerm α),
    let d := binderDepth positive pred
    let result := residualIndex positive pred excess
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm d count))) →
    Nonempty (Derivation B Γ (repeatGraph cursorStep (rawCons z excess) count (rawCons entries z))) →
    G B Γ (stackMatrixBound H) (suc (boundTerm ty result)) ![entries,d,boundTerm ty index]

def BoundHitRun : Prop :=
  ∀ (H : Program 2) (positive : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries pred ty index count addr rest raw image : OTerm α),
    let d := binderDepth positive pred
    Nonempty (Derivation B Γ (eqn index (OrdinaryArithmetic.addTerm d count))) →
    Nonempty (Derivation B Γ (repeatGraph cursorStep
      (rawCons (rawCons (rawCons ty addr) rest) z) count (rawCons entries z))) →
    G B Γ rawLeast raw ![addr] →
    G B Γ H (suc image) ![raw,d] →
    (Nonempty (Derivation B Γ (eqn d z)) → Nonempty (Derivation B Γ (eqn raw image))) →
    G B Γ (stackMatrixBound H) (suc image) ![entries,d,boundTerm ty index]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundTypedRunsTargetsV1
