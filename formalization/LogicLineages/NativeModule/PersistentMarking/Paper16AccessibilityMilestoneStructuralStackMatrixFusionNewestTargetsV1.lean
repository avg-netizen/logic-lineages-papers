module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixPushCursorTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2

/-! The three genuine matrix runs when the index meets the new binder. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixSeed)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def BoundFusionRuns {α : Type} (H : Program 2) (B : Positive (Fin 1)) (Γ : List (Formula α))
    (old entry arg depth ty index raised image : OTerm α) : Prop :=
  let raw := boundTerm ty index
  G B Γ (stackMatrixSeed H) (suc raised) ![old,suc depth,raw] ∧
  G B Γ (stackMatrixSeed H) (suc image) ![rawCons entry old,depth,raw] ∧
  G B Γ (singletonMatrixValue (boundInstance H)) (suc image) ![arg,depth,raised]

def MatrixFusionAtLocalBound : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old entry arg depth ty index : OTerm α),
    Nonempty (Derivation B Γ (ltF index (suc depth))) →
    BoundFusionRuns H B Γ old entry arg (suc depth) ty index (boundTerm ty index) (boundTerm ty index)

def MatrixFusionAtNewestZero : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old entryTy address arg ty : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast arg address)) →
    BoundFusionRuns H B Γ old (rawCons entryTy address) arg z ty z (boundTerm ty z) arg

def MatrixFusionAtNewestPositive : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old entryTy address arg depth ty image : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast arg address)) →
    G B Γ H (suc image) ![arg,suc depth] →
    BoundFusionRuns H B Γ old (rawCons entryTy address) arg (suc depth) ty (suc depth)
      (boundTerm ty (suc depth)) image

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFusionNewestTargetsV1
