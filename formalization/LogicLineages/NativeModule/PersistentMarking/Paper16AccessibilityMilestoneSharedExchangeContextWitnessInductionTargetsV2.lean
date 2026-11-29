module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionTargets

/-! Induct on the physical incoming witness in the actual fixed body.
Each smaller witness is reusable at its own context, type and lower budget. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (existsOne)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)

def boundedContextResult {α : Type} (raw : Program 5) (ctx ty q r bound fresh : OTerm α) : Formula α :=
  programGraph raw (suc z) ![ctx,ty,q,fresh,r] ⊓ ltF fresh (suc bound)

def boundedContextOutputBody {α : Type} (raw : Program 5) (ctx ty q r bound : OTerm α) : Formula (α ⊕ Fin 1) :=
  boundedContextResult raw (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (q.relabel Sum.inl) (r.relabel Sum.inl)
    (bound.relabel Sum.inl) (.var (.inr 0))

def boundedContextOutput {α : Type} (raw : Program 5) (ctx ty q r bound : OTerm α) : Formula α :=
  existsOne (boundedContextOutputBody raw ctx ty q r bound)

def boundedContextFacts {α : Type} (Q : Program 3) (raw : Program 5)
    (incoming : OTerm α) (v : Fin 7 → OTerm α) : Formula α :=
  windowAt Q (v 0) (v 1) (v 2) ⊓ (windowAt Q (v 0) (v 1) (v 3) ⊓
    (programGraph raw (suc z) ![v 0,v 1,v 2,incoming,v 3] ⊓
      (ltF (v 2) (suc (v 4)) ⊓ (ltF (v 3) (suc (v 4)) ⊓ (ltF (v 4) (suc (v 5)) ⊓
        programGraph wrappedFuelLoop (v 6) ![v 4,v 5])))))

def boundedContextLaw {α : Type} (Q : Program 3) (raw : Program 5)
    (incoming : OTerm α) (v : Fin 7 → OTerm α) : Formula α :=
  (boundedContextFacts Q raw incoming v).imp (boundedContextOutput raw (v 0) (v 1) (v 2) (v 3) (v 6))

def boundedContextMatrix {α : Type} (Q : Program 3) (raw : Program 5) (incoming : OTerm α) : Formula (α ⊕ Fin 7) :=
  boundedContextLaw Q raw (incoming.relabel Sum.inl) (fun i => .var (.inr i))

def boundedContextAt {α : Type} (Q : Program 3) (raw : Program 5) (incoming : OTerm α) : Formula α :=
  allBlock (boundedContextMatrix Q raw incoming)

def boundedContextPredicate {α : Type} (Q : Program 3) (raw : Program 5) : Formula (α ⊕ Fin 1) :=
  boundedContextAt Q raw (.var (.inr 0))

def boundedContextBelow {α : Type} (Q : Program 3) (raw : Program 5) (incoming : OTerm α) : Formula α :=
  below (boundedContextPredicate Q raw) incoming

def BoundedContextStepAt (Q : Program 3) (raw : Program 5) (B : Positive (Fin 1)) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (incoming : OTerm α) (v : Fin 7 → OTerm α),
    D B Γ (boundedContextBelow Q raw incoming) → D B Γ (boundedContextFacts Q raw incoming v) →
    D B Γ (boundedContextOutput raw (v 0) (v 1) (v 2) (v 3) (v 6))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
