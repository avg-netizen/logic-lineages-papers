module

public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.ClosedTransportTargets

/-! Open equations for the existing sparse lexical slot checker. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatProgram)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext slotCheck)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def dropOneContext : Program 1 := branch (.projection 0) (constantZero 1) cellTail

def LexicalDropShift : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (idx ty context remaining : OTerm α),
    G B Γ dropContext remaining ![suc idx,rawCons ty context] ↔
      G B Γ dropContext remaining ![idx,context]

def LexicalSlotNewest : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (entryTy context ty : OTerm α),
    G B Γ slotCheck (suc z) ![z,rawCons entryTy context,ty] ↔
      Nonempty (Derivation B Γ (eqn entryTy ty))

def LexicalSlotOlder : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (idx entryTy context ty : OTerm α),
    G B Γ slotCheck (suc z) ![suc idx,rawCons entryTy context,ty] ↔
      G B Γ slotCheck (suc z) ![idx,context,ty]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1
