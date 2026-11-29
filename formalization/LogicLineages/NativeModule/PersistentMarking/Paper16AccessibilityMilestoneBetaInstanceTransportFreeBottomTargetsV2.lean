module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawIntroProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaSyntaxRowTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchNumericProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction branch)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRootDispatchAlgorithm (fixed)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (TypeSyntaxCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (compareNumbers)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest emitRawBottom)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm)

def freeBottomPayload {α : Type} : OTerm α := rawCons (numeral 7) z

/-- Rule seven at an exact free source: the real zero-field payload,
source type validation, and equality to the original emitted bottom. -/
def freeBottomLeaf (T : Program 1) : Program 3 :=
  conjunction (guard 7 0)
    (conjunction (.composition T ![frameSlot 0 0])
      (.composition compareNumbers ![.projection 2,onRaw emitRawBottom 0]))

/-- Only the free-source branch of tag seven is given a transparent
original proof surface. All other raw source branches keep their leaf. -/
def freeBottomFront (T : Program 1) (leaf : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 7 then branch (onRaw freeTest 0) (leaf tag) (freeBottomLeaf T) else leaf tag

def FreeBottomFrontFit : Prop :=
  ∀ T : Program 1, TypeSyntaxCalibrated T →
    ∀ (xs : Entries) (heads : List Nat) (leaf : Nat → Program 3),
      LeafFit (fixed xs heads) leaf → LeafFit (fixed xs heads) (freeBottomFront T leaf)

def FreeBottomLeafOpen : Prop :=
  ∀ (T : Program 1) (leaf : Nat → Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ty n : OTerm α),
    D B Γ (unary T (suc z) ty) →
    D B Γ (bit (freeBottomFront T leaf 7) ![freeTerm ty n,freeBottomPayload,bottomTerm ty])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

