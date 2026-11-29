module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenHitProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof
  (outputTransport projectionValue successorValue zeroSuccessorCases programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess rejectOfGreater rejectOfEqual)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename binaryInputsRename)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open NumberedWindowInternalLiteralSingletonAtomsOpenProof (exact_OpenSingletonRetain)
open NumberedWindowInternalLiteralSingletonBoundMachineProof
  (boundInstance boundBeforeDepth boundAtDepth boundLowered shiftedInsertion directInsertion)
open NumberedWindowInternalLiteralSingletonBoundOpenEvaluationProof (readBoundComparison)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
  (exact_OpenBoundLoweredOfPredecessor exact_OpenPredOneSuccessor)
open NumberedWindowInternalLiteralSingletonBoundOpenHitProof (exact_OpenShiftedInsertionPositive)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepBound (H : Program 2) (arg depth ty index : OTerm α)
    (before : D B Γ (ltF index depth)) :
    D B Γ (programGraph (boundInstance H) (suc (namedTerm 1 ty index))
      ![arg,depth,namedTerm 1 ty index]) := by
  let raw := namedTerm 1 ty index
  let xs : Fin 3 → OTerm α := ![arg,depth,raw]
  have early : D B Γ (programGraph boundBeforeDepth (suc z) xs) :=
    readBoundComparison ltTest arg depth ty index (suc z) (acceptOfLess index depth before)
  exact successorBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton (suc raw) z xs early (exact_OpenSingletonRetain arg depth raw)

private theorem lowerBound (H : Program 2) (arg depth ty index lowered : OTerm α)
    (past : D B Γ (ltF depth index)) (pred : D B Γ (unary predOne lowered index)) :
    D B Γ (programGraph (boundInstance H) (suc (namedTerm 1 ty lowered))
      ![arg,depth,namedTerm 1 ty index]) := by
  let xs : Fin 3 → OTerm α := ![arg,depth,namedTerm 1 ty index]
  let out := suc (namedTerm 1 ty lowered)
  have notEarly : D B Γ (programGraph boundBeforeDepth z xs) :=
    readBoundComparison ltTest arg depth ty index z (rejectOfGreater index depth past)
  have notHit : D B Γ (programGraph boundAtDepth z xs) :=
    readBoundComparison equalityTest arg depth ty index z (rejectBackwardOrder index depth past)
  have loweredAt := exact_OpenBoundLoweredOfPredecessor arg depth ty index lowered pred
  have chosen := zeroBranchIntro boundAtDepth boundLowered (shiftedInsertion H) out xs notHit loweredAt
  exact zeroBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
    retainSingleton out xs notEarly chosen


private theorem hitInsertion (H : Program 2) (arg depth raw image : OTerm α)
    (shift : D B Γ (programGraph H (suc image) ![arg,depth]))
    (zeroImage : D B Γ ((eqn depth z).imp (eqn arg image))) :
    D B Γ (programGraph (shiftedInsertion H) (suc image) ![arg,depth,raw]) := by
  let tape : Fin 3 → OTerm α := ![arg,depth,raw]
  let goal := programGraph (shiftedInsertion H) (suc image) tape
  apply zeroSuccessorCases Γ depth goal
  · let H0 := eqn depth z
    let Δ := H0 :: Γ
    have zero : D B Δ H0 := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨law⟩ := withHyp zeroImage H0
    have same : D B Δ (eqn arg image) := zero.map (Derivation.implicationElimination law)
    have depthZero : D B Δ (programGraph (.projection (1 : Fin 3)) z tape) :=
      outputTransport (.projection 1) depth z tape zero (projectionValue 1 tape)
    have kept : D B Δ (programGraph directInsertion (suc arg) tape) :=
      unaryValue .succ (.projection 0) (suc arg) arg tape (successorValue ![arg]) (projectionValue 0 tape)
    have chosen := outputTransport directInsertion (suc arg) (suc image) tape (same.map congSuc) kept
    exact zeroBranchIntro (.projection 1) directInsertion (.composition H ![.projection 0,.projection 1])
      (suc image) tape depthZero chosen
  · intro β j Δ prior keep equal
    let a := arg.relabel j
    let d := depth.relabel j
    let r := raw.relabel j
    let out := image.relabel j
    have original := renameInto shift j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel] at original
    have shifted : D B Δ (programGraph H (suc out) ![a,suc prior]) :=
      inputsTransport H (suc out) ![a,d] ![a,suc prior] (fun i =>
        Fin.cases ⟨refl _⟩ (Fin.cases equal (fun k => Fin.elim0 k)) i) original
    have shown := exact_OpenShiftedInsertionPositive H a prior r (suc out) shifted
    simp only [goal,tape,programRename,tripleInputsRename,sucRelabel]
    exact inputsTransport (shiftedInsertion H) (suc out) ![a,suc prior,r] ![a,d,r] (fun i =>
      Fin.cases ⟨refl _⟩ (Fin.cases (equal.map symm) (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) i) shown

theorem exact_OpenLexicalSingletonRuns : OpenLexicalSingletonRuns := by
  intro H B α Γ arg depth ty index raw
  constructor
  · exact keepBound H arg depth ty index
  constructor
  · intro older past equal
    have pred : D B Γ (unary predOne older index) :=
      inputsTransport predOne older ![suc older] ![index] (fun i => by
        obtain rfl := Fin.eq_zero i
        exact equal.map symm) (exact_OpenPredOneSuccessor older)
    exact lowerBound H arg depth ty index older past pred
  · intro image equal hit zeroImage
    let tape : Fin 3 → OTerm α := ![arg,depth,raw]
    have notEarly : D B Γ (programGraph boundBeforeDepth z tape) :=
      readBoundComparison ltTest arg depth ty index z (rejectOfEqual index depth equal)
    have sameIndex : D B Γ (programGraph boundAtDepth (suc z) tape) :=
      readBoundComparison equalityTest arg depth ty index (suc z) (equalityOfEqual index depth equal)
    have inserted := hitInsertion H arg depth raw image hit zeroImage
    have chosen := successorBranchIntro boundAtDepth boundLowered (shiftedInsertion H)
      (suc image) z tape sameIndex inserted
    exact zeroBranchIntro boundBeforeDepth (branch boundAtDepth boundLowered (shiftedInsertion H))
      retainSingleton (suc image) tape notEarly chosen

#print axioms exact_OpenLexicalSingletonRuns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
