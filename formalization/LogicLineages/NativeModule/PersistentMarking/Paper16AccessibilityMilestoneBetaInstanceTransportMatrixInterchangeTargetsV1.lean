module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def matrixPass {α : Type} (term : Bool) (P : Program 3)
    (input base depth raw out : OTerm α) : Formula α :=
  matrixColumnReport term P input (OrdinaryArithmetic.addTerm base depth) raw out

def interchangeColumn {α : Type} (term : Bool) (F G J L : Program 3)
    (raw a b c e af bf cf ef depth leftInner left rightInner right : OTerm α) : Formula α :=
  ((matrixPass term F a af depth raw leftInner ⊓ matrixPass term G b bf depth leftInner left) ⊓
    (matrixPass term J c cf depth raw rightInner ⊓ matrixPass term L e ef depth rightInner right)).imp
    (eqn left right)

def interchangeBoundBody {α : Type} (F G J L : Program 3) (a b c e af bf cf ef : OTerm α) :
    Formula (α ⊕ Fin 7) :=
  let v : Fin 7 → OTerm (α ⊕ Fin 7) := fun i => .var (.inr i)
  interchangeColumn true F G J L (boundTerm (v 0) (v 1))
    (a.relabel Sum.inl) (b.relabel Sum.inl) (c.relabel Sum.inl) (e.relabel Sum.inl)
    (af.relabel Sum.inl) (bf.relabel Sum.inl) (cf.relabel Sum.inl) (ef.relabel Sum.inl)
    (v 2) (v 3) (v 4) (v 5) (v 6)

def interchangeBound {α : Type} (F G J L : Program 3) (a b c e af bf cf ef : OTerm α) :
    Formula α :=
  allBlock (interchangeBoundBody F G J L a b c e af bf cf ef)

def interchangeClause {α : Type} (F G J L : Program 3)
    (raw a b c e af bf cf ef depth li lo ri ro : OTerm α) : Formula α :=
  (interchangeBound F G J L a b c e af bf cf ef).imp
    (interchangeColumn true F G J L raw a b c e af bf cf ef depth li lo ri ro ⊓
      interchangeColumn false F G J L raw a b c e af bf cf ef depth li lo ri ro)

def interchangeBody {α : Type} (F G J L : Program 3) (raw : OTerm α) : Formula (α ⊕ Fin 13) :=
  let v : Fin 13 → OTerm (α ⊕ Fin 13) := fun i => .var (.inr i)
  interchangeClause F G J L (raw.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)

def interchangeAt {α : Type} (F G J L : Program 3) (raw : OTerm α) : Formula α :=
  allBlock (interchangeBody F G J L raw)

def interchangePredicate {α : Type} (F G J L : Program 3) : Formula (α ⊕ Fin 1) :=
  interchangeAt F G J L (.var (.inr 0))

def interchangeBelow {α : Type} (F G J L : Program 3) (raw : OTerm α) : Formula α :=
  below (interchangePredicate F G J L) raw

def MatrixInterchange : Prop :=
  ∀ (F G J L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (interchangeAt F G J L raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
