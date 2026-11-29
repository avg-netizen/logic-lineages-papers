module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

/-- The old frame runs one binder below the pushed frame. The actual
intermediate singleton runs at the pushed frame's depth, before the same
codomain selection is applied. -/
def fusionColumn {α : Type} (term : Bool) (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α) : Formula α :=
  (matrixColumnReport term F env (suc depth) raw intermediate ⊓
    matrixColumnReport term J pushed depth raw result).imp
    (matrixColumnReport term G arg depth intermediate result)

def fusionBoundMatrix {α : Type} (F G J : Program 3) (env arg pushed : OTerm α) :
    Formula (α ⊕ Fin 5) :=
  let v : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  fusionColumn true F G J (boundTerm (v 1) (v 2))
    (env.relabel Sum.inl) (arg.relabel Sum.inl) (pushed.relabel Sum.inl) (v 0) (v 3) (v 4)

/-- A policy at the same actual old frame, raw argument and pushed frame,
for all literal bound positions and every actual output of the
surrounding original matrix. -/
def fusionBoundPolicy {α : Type} (F G J : Program 3) (env arg pushed : OTerm α) : Formula α :=
  allBlock (fusionBoundMatrix F G J env arg pushed)

def fusionClause {α : Type} (F G J : Program 3)
    (raw env arg pushed depth intermediate result : OTerm α) : Formula α :=
  (fusionBoundPolicy F G J env arg pushed).imp
    (fusionColumn true F G J raw env arg pushed depth intermediate result ⊓
      fusionColumn false F G J raw env arg pushed depth intermediate result)

def fusionMatrix {α : Type} (F G J : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 6) :=
  let v : Fin 6 → OTerm (α ⊕ Fin 6) := fun i => .var (.inr i)
  fusionClause F G J (raw.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def fusionAtRaw {α : Type} (F G J : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (fusionMatrix F G J raw)

def fusionPredicate {α : Type} (F G J : Program 3) : Formula (α ⊕ Fin 1) :=
  fusionAtRaw F G J (.var (.inr 0))

def fusionBelowRaw {α : Type} (F G J : Program 3) (raw : OTerm α) : Formula α :=
  below (fusionPredicate F G J) raw

def MatrixFusionStep : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (fusionBelowRaw F G J raw) → D B Γ (fusionAtRaw F G J raw)

def MatrixFusion : Prop :=
  ∀ (F G J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (fusionAtRaw F G J raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
