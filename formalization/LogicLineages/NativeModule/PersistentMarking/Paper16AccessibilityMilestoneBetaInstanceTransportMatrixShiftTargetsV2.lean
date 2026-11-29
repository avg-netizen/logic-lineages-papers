module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowShiftTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalArithmeticPrograms (addition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowShiftAlgorithm (output)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundType boundIndex boundBeforeDepth ShiftHitFit)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

def shiftedMatrixIndex : Program 3 :=
  .composition addition ![boundIndex,.projection 0]

def shiftedMatrixNode : Program 3 :=
  consOf (literal 3 1) (consOf boundType (consOf shiftedMatrixIndex (constantZero 3)))

def shiftedMatrixReport : Program 3 :=
  .composition .succ (fun _ : Fin 1 => shiftedMatrixNode)

def matrixShiftBound : Program 3 :=
  branch boundBeforeDepth shiftedMatrixReport retainSingleton

/-- The argument coordinate of the same matrix is now the shift amount.
Its depth is the cutoff and rises by one on an actual lambda child. -/
def matrixShiftValue : Program 3 := singletonMatrixValue matrixShiftBound

def matrixShift (V : Program 1) : Program 3 :=
  branch (onRaw V 2) (constantOne 3) matrixShiftValue

/-- The exact original singleton/stack shift convention, including the
original result one when the inserted raw term fails syntax. -/
def matrixShiftHit (V : Program 1) : Program 2 :=
  .composition (matrixShift V) ![.projection 1,constantZero 2,.projection 0]

def MatrixBoundShiftValue : Prop :=
  ∀ amount cutoff ty index : Nat,
    evaluate matrixShiftBound
      (amount ::ᵥ cutoff ::ᵥ NumberedWindowFieldAlgorithm.packNode 1 [ty,index] ::ᵥ nil) =
      NumberedWindowFieldAlgorithm.packNode 1 [ty,if index < cutoff then index else index+amount]+1

def MatrixShiftFits : Prop :=
  ∀ (V : Program 1), ActualRawSyntax V →
    (∀ amount cutoff raw : Nat, evaluate (matrixShift V) (amount ::ᵥ cutoff ::ᵥ raw ::ᵥ nil) =
      ((output amount cutoff raw).1).getD 0 + 1) ∧ ShiftHitFit (matrixShiftHit V)

def OpenMatrixShiftBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (amount cutoff ty index : OTerm α),
    let raw := namedTerm 1 ty index
    (D B Γ (ltF index cutoff) →
      D B Γ (programGraph matrixShiftBound (suc raw) ![amount,cutoff,raw])) ∧
    (D B Γ (ltF cutoff (suc index)) →
      D B Γ (programGraph matrixShiftBound
        (suc (namedTerm 1 ty (OrdinaryArithmetic.addTerm index amount))) ![amount,cutoff,raw]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
