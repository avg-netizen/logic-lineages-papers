module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationDefinitions

/-! Physical context relation for a simultaneous frame below a common local binder prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatProgram repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (matrixContextAt OpenLexicalMatrixContextPush)

def prefixMatchTest : Program 1 :=
  conjunction cellGood
    (conjunction (applyUnary cellGood cellHead)
      (conjunction (applyUnary cellGood cellTail)
        (binary equalityTest (applyUnary cellHead cellHead) (applyUnary cellHead cellTail))))

def prefixDropPair : Program 1 :=
  consOf (applyUnary cellTail cellHead) (applyUnary cellTail cellTail)

def prefixStep : Program 1 := branch prefixMatchTest (constantZero 1) prefixDropPair

def prefixInitial : Program 4 := consOf (.projection 2) (.projection 3)

def prefixState : Program 4 := .composition (repeatProgram prefixStep) ![.projection 1,prefixInitial]

def prefixFrameCode : Program 2 :=
  let src := callOne cellHead (.projection 1)
  let dst := callOne cellTail (.projection 1)
  consOf src (consOf dst (consOf (.projection 0) (constantZero 2)))

def prefixFrameGuard (scalar : Program 1) : Program 2 :=
  conjunction (callOne cellGood (.projection 1)) (callOne (checkedFrame scalar) prefixFrameCode)

def stackLexicalContext (scalar : Program 1) : Program 4 :=
  .composition (prefixFrameGuard scalar) ![.projection 0,prefixState]

def PrefixStepPush : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (dom src dst : OTerm α),
    G B Γ prefixStep (rawCons src dst) ![rawCons (rawCons dom src) (rawCons dom dst)]

def PrefixFrameRows : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries src dst : OTerm α),
    (G B Γ (prefixFrameGuard scalar) (suc z) ![entries,rawCons src dst] ↔
      G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries])

def StackLexicalContextInitial : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries src dst : OTerm α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries] →
    Nonempty (Derivation B Γ (matrixContextAt (stackLexicalContext scalar) entries z src dst))

def StackLexicalContextPush : Prop := ∀ scalar, OpenLexicalMatrixContextPush (stackLexicalContext scalar)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1
