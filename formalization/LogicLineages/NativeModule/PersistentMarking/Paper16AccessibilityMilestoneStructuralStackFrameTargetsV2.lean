module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1

/-! The frame push biconditionals after their physical field premises. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (atInput)

open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm framePush)

def FramePushZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty u out dst uty : OTerm α),
    G B Γ rawContext dst ![u] → G B Γ rawResult uty ![u] →
    (G B Γ framePush (suc z) ![ty,u,z,out] ↔
      G B Γ addressGood (suc z) ![u] ∧
      Nonempty (Derivation B Γ (eqn ty uty)) ∧
      Nonempty (Derivation B Γ (eqn out (frameTerm (rawCons ty dst) dst
        (rawCons (rawCons ty u) z)))))

def FramePushPositive : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty u out dst uty priorFrom priorTo priorBare : OTerm α),
    G B Γ rawContext dst ![u] → G B Γ rawResult uty ![u] →
    (G B Γ framePush (suc z) ![ty,u,frameTerm priorFrom priorTo priorBare,out] ↔
      G B Γ addressGood (suc z) ![u] ∧
      Nonempty (Derivation B Γ (eqn ty uty)) ∧
      Nonempty (Derivation B Γ (eqn priorTo dst)) ∧
      Nonempty (Derivation B Γ (eqn out (frameTerm (rawCons ty priorFrom) dst
        (rawCons (rawCons ty u) priorBare)))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameTargetsV2
