module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalStrongInduction (below)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftHit)

def zeroShiftTerm : Program 1 :=
  .composition matrixShiftValue ![constantZero 1,constantZero 1,.projection 0]

def zeroShiftTest : Program 1 := .composition equalityTest ![zeroShiftTerm,.succ]

/-- A neutral arithmetic syntax test carrying the exact open matrix
zero output at its actual accepted original raw code. -/
def zeroShiftGuard (V : Program 1) : Program 1 := conjunction V zeroShiftTest

def zeroShiftSyntax (V TV : Program 1) : Program 1 :=
  variableFrontSyntax TV (selectedValidity (boundSyntax TV (zeroShiftGuard V)))

def MatrixZeroShiftGuardFit : Prop :=
  ∀ V, TermSyntaxCalibrated V → TermSyntaxCalibrated (zeroShiftGuard V)

def zeroShiftRaw {α : Type} (raw : OTerm α) : Formula α :=
  graph3 matrixShiftValue (suc raw) z z raw

def OpenZeroShiftGuard : Prop :=
  ∀ (V : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    D B Γ (unary (zeroShiftGuard V) (suc z) raw) ↔
      D B Γ (unary V (suc z) raw ⊓ zeroShiftRaw raw)

def shiftIdentityAt {α : Type} (V TV : Program 1) (raw : OTerm α) : Formula α :=
  (unary (unitAuxSyntax (zeroShiftSyntax V TV) TV) (suc z) raw).imp (zeroShiftRaw raw)

def shiftIdentityPredicate {α : Type} (V TV : Program 1) : Formula (α ⊕ Fin 1) :=
  shiftIdentityAt V TV (.var (.inr 0))

def shiftIdentityBelow {α : Type} (V TV : Program 1) (raw : OTerm α) : Formula α :=
  below (shiftIdentityPredicate V TV) raw

def OpenUnitZeroShift : Prop :=
  ∀ (V TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw : OTerm α),
    let Va := unitAuxSyntax (zeroShiftSyntax V TV) TV
    D B Γ (unary Va (suc z) raw) →
    D B Γ (programGraph (shiftHitLiterals Va (matrixShiftHit Va)) (suc raw) ![raw,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
