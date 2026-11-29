module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortStabilityTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! The original numerical sort after a successful physical scratch erase.
These are open graphs on the original scratch encoding. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph1 graph2)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort insert)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)

def eraseSortReports {α : Type} (raw needle code rest whole reduced rebuilt : OTerm α) : Formula α :=
  scratchEraseHit raw needle code rest ⊓
    (graph1 sort whole raw ⊓ (graph1 sort reduced rest ⊓ graph2 insert rebuilt reduced needle))

def eraseSortClause {α : Type} (raw needle code rest whole reduced rebuilt : OTerm α) : Formula α :=
  (eraseSortReports raw needle code rest whole reduced rebuilt).imp (eqn whole rebuilt)

def eraseSortMatrix {α : Type} (raw : OTerm α) : Formula (α ⊕ Fin 6) :=
  let v : Fin 6 → OTerm (α ⊕ Fin 6) := fun i => .var (.inr i)
  eraseSortClause (raw.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def eraseSortAt {α : Type} (raw : OTerm α) : Formula α := allBlock (eraseSortMatrix raw)
def eraseSortPredicate {α : Type} : Formula (α ⊕ Fin 1) := eraseSortAt (.var (.inr 0))
def eraseSortBelow {α : Type} (raw : OTerm α) : Formula α := below eraseSortPredicate raw

def SortAfterSuccessfulScratchErase : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw needle code rest whole reduced rebuilt : OTerm α),
    D B Γ (eraseSortReports raw needle code rest whole reduced rebuilt) →
    D B Γ (eqn whole rebuilt)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSortEraseTargetsV2
