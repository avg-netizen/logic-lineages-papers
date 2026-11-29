module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover constantZeroValue)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename outputTransport valueUnique zeroSuccessorCases emptyRename)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalIntrinsicBase lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftContextTargetsV2 (shiftSource shiftDest)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atState (p : Program 1) (src dst arg out : OTerm α)
    (actual : D B Γ (unary p out (rawCons src dst))) :
    D B Γ (programGraph (callOne p (.projection 1)) out ![arg,rawCons src dst]) := by
  apply compositionValue p (fun _ : Fin 1 => .projection 1) out ![arg,rawCons src dst]
    ![rawCons src dst] actual
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![arg,rawCons src dst]

private theorem seenCandidate (P : LexicalPrograms) (src dst arg out : OTerm α)
    (actual : D B Γ (graph2 (lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements)
      out dst arg)) :
    D B Γ (programGraph (singletonCandidate P) out ![arg,rawCons src dst]) := by
  let tape : Fin 2 → OTerm α := ![arg,rawCons src dst]
  obtain ⟨node⟩ := canonicalCell (body := B) (Γ := Γ) src dst
  apply compositionValue (lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements)
    ![shiftDest,.projection 0] out tape (Fin.cons dst (Fin.cons arg Fin.elim0)) actual
  intro i
  exact Fin.cases (atState cellTail src dst arg dst
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight node)⟩)
    (Fin.cases (projectionValue 0 tape) (fun j => Fin.elim0 j)) i

private theorem prepared (P : LexicalPrograms) (src dst arg dom : OTerm α)
    (typed : D B Γ (lexicalReport P dst arg dom)) :
    D B Γ (programGraph (singletonTail P) (suc z) ![arg,rawCons src dst]) ↔
      D B Γ (eqn src (rawCons dom dst)) := by
  let tape : Fin 2 → OTerm α := ![arg,rawCons src dst]
  let expected := rawCons dom dst
  let tested : Program 2 := .composition equalityTest ![shiftSource,singletonExpectedContext P]
  obtain ⟨node⟩ := canonicalCell (body := B) (Γ := Γ) src dst
  have good := atState cellGood src dst arg (suc z) ⟨Derivation.conjunctionLeft node⟩
  have x := atState cellHead src dst arg src ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight node)⟩
  have y := atState cellTail src dst arg dst ⟨Derivation.conjunctionRight (Derivation.conjunctionRight node)⟩
  have positive := seenCandidate P src dst arg (suc dom) typed
  have ty := unaryValue predecessor (singletonCandidate P) dom (suc dom) tape (predecessorSuccessor dom) positive
  have key := consOfGraph (callOne predecessor (singletonCandidate P)) shiftDest dom dst tape ty y
  have fields : ∀ i : Fin 2,
      D B Γ (programGraph ((![shiftSource,singletonExpectedContext P] : Fin 2 → Program 2) i)
        ((![src,expected] : Fin 2 → OTerm α) i) tape) := by
    intro i
    exact Fin.cases x (Fin.cases key (fun j => Fin.elim0 j)) i
  constructor
  · intro accepted
    obtain ⟨both⟩ := conjunctionRecover (callOne cellGood (.projection 1)) (singletonTailCheck P) tape accepted
    have run := successorBranchElim (singletonCandidate P) (constantZero 2) tested (suc z) dom tape
      positive ⟨Derivation.conjunctionRight both⟩
    have comp := compositionRecover equalityTest ![shiftSource,singletonExpectedContext P]
      (suc z) tape ![src,expected] run fields
    exact equalityOfAcceptance src expected comp
  · intro same
    have check := compositionValue equalityTest ![shiftSource,singletonExpectedContext P]
      (suc z) tape ![src,expected] (equalityOfEqual src expected same) fields
    exact conjunctionAccept (callOne cellGood (.projection 1)) (singletonTailCheck P) tape good
      (successorBranchIntro (singletonCandidate P) (constantZero 2) tested (suc z) dom tape positive check)

theorem exact_OpenLexicalSingletonTailIntro : OpenLexicalSingletonTailIntro := by
  intro P B α Γ dst arg dom typed
  exact (prepared P (rawCons dom dst) dst arg dom typed).mpr ⟨refl _⟩

private theorem noCandidate (P : LexicalPrograms) (src dst arg : OTerm α) (goal : Formula α)
    (none : D B Γ (graph2 (lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements) z dst arg))
    (held : D B Γ (programGraph (singletonTail P) (suc z) ![arg,rawCons src dst])) :
    D B Γ goal := by
  let tape : Fin 2 → OTerm α := ![arg,rawCons src dst]
  obtain ⟨both⟩ := conjunctionRecover (callOne cellGood (.projection 1)) (singletonTailCheck P) tape held
  have chosen := seenCandidate P src dst arg z none
  have zero : D B Γ (programGraph (singletonTailCheck P) z tape) :=
    zeroBranchIntro (singletonCandidate P) (constantZero 2) _ z tape chosen (constantZeroValue tape)
  obtain ⟨bad⟩ := valueUnique (singletonTailCheck P) (suc z) z tape ⟨Derivation.conjunctionRight both⟩ zero
  exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

set_option maxHeartbeats 760000 in
theorem exact_OpenLexicalSingletonTailCases : OpenLexicalSingletonTailCases := by
  intro P B α Γ src dst arg goal held use
  let X := lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements
  apply programCases X (Fin.cons dst (Fin.cons arg Fin.elim0)) goal
  intro β j Δ answer keep observed
  let x := src.relabel j
  let y := dst.relabel j
  let a := arg.relabel j
  have actual := renameInto held j Δ keep
  simp only [programRename,binaryInputsRename,rawConsRename,zRelabel,sucRelabel] at actual
  have run : D B Δ (graph2 X answer y a) := by
    simpa only [graph2,consTermRename,emptyRename,y,a] using observed
  apply zeroSuccessorCases Δ answer (goal.relabel j)
  · let H := eqn answer z
    have deflt : D B (H :: Δ) (graph2 X z y a) :=
      outputTransport X answer z (Fin.cons y (Fin.cons a Fin.elim0))
        ⟨Derivation.hypothesis List.mem_cons_self⟩ (withHyp run H)
    exact noCandidate P x y a (goal.relabel j) deflt (withHyp actual H)
  · intro γ k Ξ dom stay equal
    let m := k ∘ j
    let x' := src.relabel m
    let y' := dst.relabel m
    let a' := arg.relabel m
    have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
      intro f mem
      exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
    have found := renameInto run k Ξ stay
    simp only [graph2Rename,y,a,Term.relabel_relabel] at found
    have typed : D B Ξ (lexicalReport P y' a' dom) :=
      outputTransport X (answer.relabel k) (suc dom) (Fin.cons y' (Fin.cons a' Fin.elim0)) equal found
    have active := renameInto held m Ξ retain
    simp only [programRename,binaryInputsRename,rawConsRename,zRelabel,sucRelabel] at active
    have shape := (prepared P x' y' a' dom typed).mp active
    rw [formulaRelabelComposition]
    exact use γ m Ξ dom retain shape typed

#print axioms exact_OpenLexicalSingletonTailIntro
#print axioms exact_OpenLexicalSingletonTailCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailProofV1
