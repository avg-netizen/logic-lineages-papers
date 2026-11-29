module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Construct the exact bounded contextual lambda callback, with the
original witness strictly above its child and all original wrappers.
Frozen target5c8c627a26f9be07cd4db61b3671f5410f8f87531e96fc8378e670ea83b8568f. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaFallbackFrameProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof (exact_OpenLambdaRead)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback lambdaWitnessSmaller)
open NumberedWindowInternalLiteralBoundedFallback
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux auxiliaryFallback)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicFallback)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot sameSlot termShape)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparsePathEnvelope (field exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell packedArity)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unboundedFrame (other : Program 3) (binder a child b : OTerm α) :
    D B Γ (programGraph (lambdaFallback other) (frameValueTerm a child b)
      ![rawLambdaTerm binder a,lambdaWitnessTerm child,rawLambdaTerm binder b]) := by
  let q := rawLambdaTerm binder a
  let w := lambdaWitnessTerm child
  let r := rawLambdaTerm binder b
  let xs : Fin 3 → OTerm α := ![q,w,r]
  obtain ⟨leftShape,leftBinder,leftBody⟩ := exact_OpenLambdaRead (B := B) (Γ := Γ) binder a
  obtain ⟨rightShape,rightBinder,rightBody⟩ := exact_OpenLambdaRead (B := B) (Γ := Γ) binder b
  have childSlot : D B Γ (unary (field 0) child w) :=
    (packedNode (literal 1 1) (numeral 1) [child] (literalGraph 1 ![w])).2.1
  have bodyA := onTape (field 1) 0 a xs leftBody
  have bodyB := onTape (field 1) 2 b xs rightBody
  have witnessChild := onTape (field 0) 1 child xs childSlot
  have last := consOfGraph (frameSlot 1 2) (constantZero 3) b z xs bodyB (constantZeroValue xs)
  have middle := consOfGraph (frameSlot 0 1) (consOf (frameSlot 1 2) (constantZero 3))
    child (rawCons b z) xs witnessChild last
  let emit := consOf (frameSlot 1 0) (consOf (frameSlot 0 1) (consOf (frameSlot 1 2) (constantZero 3)))
  have all := consOfGraph (frameSlot 1 0) (consOf (frameSlot 0 1) (consOf (frameSlot 1 2) (constantZero 3)))
    a (rawCons child (rawCons b z)) xs bodyA middle
  have emitted : D B Γ (programGraph emitLambdaFrame (frameValueTerm a child b) xs) := by
    apply compositionValue .succ (fun _ : Fin 1 => emit) (frameValueTerm a child b) xs
      ![(packedBody [a,child,b])] (successorValue ![(packedBody [a,child,b])])
    intro i
    obtain rfl := Fin.eq_zero i
    exact all
  have same : D B Γ (bit (sameSlot 0) xs) := by
    apply compositionValue equalityTest ![frameSlot 0 0,frameSlot 0 2] (suc z) xs ![binder,binder]
      (equalitySelf binder)
    intro i
    exact Fin.cases (onTape (field 0) 0 binder xs leftBinder)
      (Fin.cases (onTape (field 0) 2 binder xs rightBinder) (fun i => Fin.elim0 i)) i
  have guarded : D B Γ (bit lambdaFrameGuard xs) :=
    conjunctionAccept _ _ xs (onTape rawLambdaShape 0 (suc z) xs leftShape)
      (conjunctionAccept _ _ xs (onTape rawLambdaShape 2 (suc z) xs rightShape) same)
  have picked : D B Γ (programGraph chosenLambdaFrame (frameValueTerm a child b) xs) :=
    successorBranchIntro lambdaFrameGuard (constantZero 3) emitLambdaFrame (frameValueTerm a child b) z xs guarded emitted
  have witnessShape : D B Γ (unary lambdaWitnessShape (suc z) w) :=
    (packedNode (literal 1 1) (numeral 1) [child] (literalGraph 1 ![w])).1
  exact successorBranchIntro lambdaWitnessTest (otherLambdaCases other) chosenLambdaFrame
    (frameValueTerm a child b) z xs (onTape lambdaWitnessShape 1 (suc z) xs witnessShape) picked

private theorem boundedFrame (other : Program 3) (binder a child b : OTerm α) :
    D B Γ (programGraph (fallback (lambdaFallback other)) (frameValueTerm a child b)
      ![rawLambdaTerm binder a,lambdaWitnessTerm child,rawLambdaTerm binder b]) := by
  let q := rawLambdaTerm binder a
  let w := lambdaWitnessTerm child
  let r := rawLambdaTerm binder b
  let candidate := frameValueTerm a child b
  let contents := packedBody [a,child,b]
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let tape : Fin 2 → OTerm α := ![candidate,w]
  have pred : D B Γ (unary predOne contents candidate) := exact_OpenPredOneSuccessor contents
  obtain ⟨outer⟩ := canonicalCell (body := B) (Γ := Γ) a (packedBody [child,b])
  obtain ⟨inner⟩ := canonicalCell (body := B) (Γ := Γ) child (packedBody [b])
  have tail : D B Γ (unary (NumberedWindowInternalSparsePathEnvelope.applyUnary cellTail predOne)
      (packedBody [child,b]) candidate) :=
    makeUnary cellTail predOne (packedBody [child,b]) candidate contents
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight outer)⟩ pred
  have childRead : D B Γ (unary childSelector child candidate) :=
    makeUnary cellHead (NumberedWindowInternalSparsePathEnvelope.applyUnary cellTail predOne) child
      candidate (packedBody [child,b]) ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight inner)⟩ tail
  have shaped : D B Γ (unary frameShape (suc z) candidate) :=
    makeUnary (exactBody 3) predOne (suc z) candidate contents (packedArity [a,child,b]) pred
  have shapeAt : D B Γ (programGraph (atCandidate frameShape) (suc z) tape) := by
    apply compositionValue frameShape ![.projection 0] (suc z) tape ![candidate] shaped
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 tape
  have childAt : D B Γ (programGraph (atCandidate childSelector) child tape) := by
    apply compositionValue childSelector ![.projection 0] child tape ![candidate] childRead
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 tape
  have strict : D B Γ (programGraph descends (suc z) tape) := by
    apply compositionValue ltTest ![atCandidate childSelector,.projection 1] (suc z) tape ![child,w]
      (acceptOfLess child w (lambdaWitnessSmaller child))
    intro i
    exact Fin.cases childAt (Fin.cases (projectionValue 1 tape) (fun i => Fin.elim0 i)) i
  have valid : D B Γ (programGraph admitted (suc z) tape) :=
    conjunctionAccept _ _ tape shapeAt strict
  have clipped : D B Γ (programGraph clip candidate tape) :=
    successorBranchIntro admitted (constantZero 2) (.projection 0) candidate z tape valid (projectionValue 0 tape)
  apply compositionValue clip ![lambdaFallback other,.projection 1] candidate xs tape clipped
  intro i
  exact Fin.cases (unboundedFrame other binder a child b)
    (Fin.cases (projectionValue 1 xs) (fun i => Fin.elim0 i)) i

theorem exact_OpenLambdaFallbackFrame : OpenLambdaFallbackFrame := by
  intro other B α Γ binder a child b
  let q := rawLambdaTerm binder a
  let w := lambdaWitnessTerm child
  let r := rawLambdaTerm binder b
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let value := frameValueTerm a child b
  let base := fallback (lambdaFallback other)
  have sourceNotFree : D B Γ (programGraph (onRaw freeTest 0) z xs) :=
    onTape freeTest 0 z xs (exact_OpenLiteralOtherTag 0 2 2 [binder,a] (by decide))
  have sourceNotBottom : D B Γ (programGraph (onRaw bottomTest 0) z xs) :=
    onTape bottomTest 0 z xs (exact_OpenLiteralOtherTag 3 2 1 [binder,a] (by decide))
  have sourceNotAux : D B Γ (programGraph sourceIsAux z xs) :=
    onTape termShape 0 z xs (exact_OpenLiteralOtherTag 6 2 4 [binder,a] (by decide))
  have clipped : D B Γ (programGraph base value xs) := boundedFrame other binder a child b
  have noBottom : D B Γ (programGraph (branch (onRaw bottomTest 0) base (constantZero 3)) value xs) :=
    zeroBranchIntro (onRaw bottomTest 0) base (constantZero 3) value xs sourceNotBottom clipped
  have atoms : D B Γ (programGraph (atomicFallback base) value xs) :=
    zeroBranchIntro (onRaw freeTest 0) (branch (onRaw bottomTest 0) base (constantZero 3)) (constantZero 3)
      value xs sourceNotFree noBottom
  exact zeroBranchIntro sourceIsAux (atomicFallback base)
    (branch NumberedWindowInternalSparseRawTick.tagFiveTest (constantZero 3)
      NumberedWindowInternalSparseRawFunctionFrame.chosenFrame) value xs sourceNotAux atoms

#print axioms exact_OpenLambdaFallbackFrame
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaFallbackFrameProofV1
