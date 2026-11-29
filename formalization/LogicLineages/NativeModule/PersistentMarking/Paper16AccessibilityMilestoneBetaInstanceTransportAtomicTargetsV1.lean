module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaMachineProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonDepthNumericProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawShapeProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)

/-- The singleton beta instance program of the selected head window. -/
abbrev selectedSingleton (V : Program 1) (H : Program 2) (seed : Program 3) : Program 2 :=
  let shift := shiftHitLiterals V H
  zeroDepthInstance (singletonLambda V shift (singletonBound V shift seed))

/-- The atomic clauses give successful original singleton graphs at
literal free, bottom, and both kinds of bound-variable body. -/
def AtomicSingletonRuns : Prop :=
  ∀ (V : Program 1) (H : Program 2) (seed : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (choice ty n : OTerm α),
    let U := selectedSingleton V H seed
    D B Γ (unary V (suc z) choice) →
    (D B Γ (unary V (suc z) (freeTerm ty n)) →
      D B Γ (programGraph U (suc (freeTerm ty n)) ![choice,freeTerm ty n])) ∧
    (D B Γ (unary V (suc z) (bottomTerm ty)) →
      D B Γ (programGraph U (suc (bottomTerm ty)) ![choice,bottomTerm ty])) ∧
    (D B Γ (unary V (suc z) (boundTerm ty z)) →
      D B Γ (programGraph U (suc choice) ![choice,boundTerm ty z])) ∧
    (D B Γ (unary V (suc z) (boundTerm ty (suc n))) →
      D B Γ (programGraph U (suc (boundTerm ty n)) ![choice,boundTerm ty (suc n)]))

/-- The equality alternative of the body-step transport at a discharged
bound-zero variable whose replacement is the same typed bottom. The
actual least/address computations on both outputs are kept. -/
def AtomicBetaRootCollapse : Prop :=
  ∀ (V : Program 1) (H : Program 2) (seed L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty x y left right a b : OTerm α),
    let U := selectedSingleton V H seed
    let bot := bottomTerm ty
    let bound := boundTerm ty z
    D B Γ (unary V (suc z) bot) →
    D B Γ (unary V (suc z) bound) →
    D B Γ (programGraph U (suc left) ![bot,bound]) →
    D B Γ (programGraph U (suc right) ![bot,bot]) →
    D B Γ (programGraph L (suc a) ![ctx,ty,left]) →
    D B Γ (programGraph L (suc b) ![ctx,ty,right]) →
    D B Γ (addressReport x ctx ty a) →
    D B Γ (addressReport y ctx ty b) →
    D B Γ (eqn y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1
