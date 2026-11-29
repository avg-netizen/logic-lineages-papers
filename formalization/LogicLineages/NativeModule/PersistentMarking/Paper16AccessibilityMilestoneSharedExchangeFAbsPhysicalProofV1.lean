module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackInverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne afterPredecessor)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackInverseProof (exact_FunctionalRawRepackOfParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (nodeGood field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeFAbsShiftArgsOneProofV1 (exact_OpenFAbsShiftArgsOneIntro)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fromUnary (p : Program 1) (read : Program 3) (val out : OTerm α) (xs : Fin 3 → OTerm α)
    (run : D B Γ (unary p out val)) (readVal : D B Γ (programGraph read val xs)) :
    D B Γ (programGraph (.composition p ![read]) out xs) := by
  apply compositionValue p ![read] out xs ![val] run
  intro i
  obtain rfl := Fin.eq_zero i
  exact readVal

private theorem afterPositive (p : Program 3) (out : OTerm α) (xs : Fin 3 → OTerm α)
    (selected : D B Γ (programGraph p (suc out) xs)) :
    D B Γ (programGraph (afterPredecessor p) out xs) := by
  have pred : D B Γ (unary predOne out (suc out)) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor out
  exact fromUnary predOne p (suc out) out xs pred selected

private theorem positiveBit (p : Program 3) (k : OTerm α) (xs : Fin 3 → OTerm α)
    (report : D B Γ (programGraph p (suc k) xs)) : D B Γ (bit (nonzeroBit p) xs) :=
  successorBranchIntro p (constantZero 3) (literal 3 1) (suc z) k xs report (literalGraph 1 xs)

private theorem binderValue (xs : Fin 3 → OTerm α) (dom : OTerm α)
    (domRun : D B Γ (programGraph fAbsDomain dom xs)) : D B Γ (programGraph fAbsFresh (boundTerm dom z) xs) := by
  unfold fAbsFresh boundTerm
  refine consOfGraph _ _ _ _ xs (literalGraph 1 xs) ?_
  refine consOfGraph _ _ _ _ xs domRun ?_
  exact consOfGraph _ _ _ _ xs (constantZeroValue xs) (constantZeroValue xs)

theorem exact_OpenFAbsPhysicalLiteral : OpenFAbsPhysicalLiteral := by
  intro B α Γ f dom cod label bs es b₁ e₁ e₂ parsed binder joined payload r q
    shiftB shiftE parse fresh appendRun packed resultEq
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let ty := rawCons dom cod
  let target := fAbsLambdaTerm f dom cod label b₁ e₂
  have rawFields := packedNode (body:=B) (Γ:=Γ) (literal 1 5) (numeral 5) [f,ty,suc label,bs,es] (literalGraph 5 ![q])
  have src : D B Γ (bit (onRaw (nodeGood (literal 1 5) 5) 0) xs) :=
    onTape (nodeGood (literal 1 5) 5) 0 (suc z) xs rawFields.1
  have h : D B Γ (programGraph (frameSlot 0 0) f xs) :=
    onTape (field 0) 0 f xs rawFields.2.1
  have a : D B Γ (programGraph (frameSlot 1 0) ty xs) :=
    onTape (field 1) 0 ty xs rawFields.2.2.1
  have l : D B Γ (programGraph (frameSlot 2 0) (suc label) xs) :=
    onTape (field 2) 0 (suc label) xs rawFields.2.2.2.1
  have left : D B Γ (programGraph (frameSlot 3 0) bs xs) :=
    onTape (field 3) 0 bs xs rawFields.2.2.2.2.1
  have right : D B Γ (programGraph (frameSlot 4 0) es xs) :=
    onTape (field 4) 0 es xs rawFields.2.2.2.2.2.1
  have cell := canonicalCell (body:=B) (Γ:=Γ) dom cod
  have arrow : D B Γ (bit (.composition cellGood ![frameSlot 1 0]) xs) :=
    fromUnary cellGood (frameSlot 1 0) ty (suc z) xs (andL cell) a
  have domRun : D B Γ (programGraph fAbsDomain dom xs) :=
    fromUnary cellHead (frameSlot 1 0) ty dom xs (andL (andR cell)) a
  have codRun : D B Γ (programGraph fAbsCodomain cod xs) :=
    fromUnary cellTail (frameSlot 1 0) ty cod xs (andR (andR cell)) a
  have labelRun : D B Γ (programGraph fAbsLabel label xs) := afterPositive (frameSlot 2 0) label xs l
  have baseRun : D B Γ (programGraph fAbsBase b₁ xs) :=
    fromUnary shiftArgsOne (frameSlot 3 0) bs b₁ xs (exact_OpenFAbsShiftArgsOneIntro B α Γ bs b₁ shiftB) left
  have shiftRun : D B Γ (programGraph fAbsShiftedExtras e₁ xs) :=
    fromUnary shiftArgsOne (frameSlot 4 0) es e₁ xs (exact_OpenFAbsShiftArgsOneIntro B α Γ es e₁ shiftE) right
  have parsedRun : D B Γ (programGraph fAbsParsedExtras (suc parsed) xs) :=
    fromUnary parser fAbsShiftedExtras e₁ (suc parsed) xs parse shiftRun
  have freshRun : D B Γ (programGraph (.composition consCode ![fAbsFresh,constantZero 3]) binder xs) := by
    apply compositionValue consCode ![fAbsFresh,constantZero 3] binder xs ![boundTerm dom z,z] fresh
    intro i
    exact Fin.cases (binderValue xs dom domRun) (Fin.cases (constantZeroValue xs) (fun n => Fin.elim0 n)) i
  have appended : D B Γ (programGraph fAbsAppendedScratch joined xs) := by
    apply compositionValue append
      ![afterPredecessor fAbsParsedExtras,.composition consCode ![fAbsFresh,constantZero 3] ]
      joined xs ![parsed,binder] appendRun
    intro i
    exact Fin.cases (afterPositive fAbsParsedExtras parsed xs parsedRun)
      (Fin.cases freshRun (fun n => Fin.elim0 n)) i
  have extraRun : D B Γ (programGraph fAbsExtras e₂ xs) :=
    fromUnary repack fAbsAppendedScratch joined e₂ xs (exact_FunctionalRawRepackOfParser e₂ joined packed) appended
  have bodyRun : D B Γ (programGraph fAbsBody (labelOutput f cod label b₁ e₂) xs) := by
    unfold fAbsBody labelOutput NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.packedBody
    refine consOfGraph _ _ _ _ xs (literalGraph 5 xs) ?_
    refine consOfGraph _ _ _ _ xs h ?_
    refine consOfGraph _ _ _ _ xs codRun ?_
    refine consOfGraph _ _ _ _ xs labelRun ?_
    refine consOfGraph _ _ _ _ xs baseRun ?_
    exact consOfGraph _ _ _ _ xs extraRun (constantZeroValue xs)
  have targetRun : D B Γ (programGraph fAbsTarget target xs) := by
    change D B Γ (programGraph fAbsTarget (rawCons (numeral 2) (rawCons dom
      (rawCons (labelOutput f cod label b₁ e₂) z))) xs)
    unfold fAbsTarget
    refine consOfGraph _ _ _ _ xs (literalGraph 2 xs) ?_
    refine consOfGraph _ _ _ _ xs domRun ?_
    exact consOfGraph _ _ _ _ xs bodyRun (constantZeroValue xs)
  have test : D B Γ (bit (.composition equalityTest ![fAbsTarget,.projection 2]) xs) := by
    apply compositionValue equalityTest ![fAbsTarget,.projection 2] (suc z) xs ![target,r]
      (equalityOfEqual target r (resultEq.map symm))
    intro i
    exact Fin.cases targetRun (Fin.cases (projectionValue 2 xs) (fun n => Fin.elim0 n)) i
  exact conjunctionAccept _ _ xs src
    (conjunctionAccept _ _ xs arrow
      (conjunctionAccept _ _ xs (positiveBit (frameSlot 2 0) label xs l)
        (conjunctionAccept _ _ xs (positiveBit fAbsParsedExtras parsed xs parsedRun) test)))

theorem exact_OpenFAbsPhysicalClosedFront : OpenFAbsPhysicalClosedFront := by
  intro V leaves B α Γ f dom cod label bs es lifted extra parsed payload q r body xs
    leaf literalRun parsedRun bodyRun
  have srcFields := (packedNode (body:=B) (Γ:=Γ) (literal 1 5) (numeral 5) [f,rawCons dom cod,suc label,bs,es] (literalGraph 5 ![q])).2
  have dstFields := (packedNode (body:=B) (Γ:=Γ) (literal 1 2) (numeral 2) [dom,body] (literalGraph 2 ![r])).2
  have readExtras : D B Γ (programGraph (frameSlot 4 0) es xs) :=
    onTape (field 4) 0 es xs srcFields.2.2.2.2.1
  have parsedAt : D B Γ (programGraph fAbsSourceExtras (suc parsed) xs) :=
    fromUnary parser (frameSlot 4 0) es (suc parsed) xs parsedRun readExtras
  have readBody : D B Γ (programGraph (frameSlot 1 2) body xs) :=
    onTape (field 1) 2 body xs dstFields.2.1
  have typed := fromUnary V (frameSlot 1 2) body (suc z) xs bodyRun readBody
  have opened := conjunctionAccept (leaves 5) fAbsLiteral xs leaf literalRun
  exact conjunctionAccept _ _ xs opened
    (conjunctionAccept _ _ xs (positiveBit fAbsSourceExtras parsed xs parsedAt) typed)

#print axioms exact_OpenFAbsPhysicalLiteral
#print axioms exact_OpenFAbsPhysicalClosedFront

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsPhysicalProofV1
