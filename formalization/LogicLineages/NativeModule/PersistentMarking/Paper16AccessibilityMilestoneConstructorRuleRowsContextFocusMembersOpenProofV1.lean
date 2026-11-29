module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue valueUnique)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne afterPredecessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parseAt (tape : Fin 3 → OTerm α) (i : Fin 3) (list : OTerm α)
    (p : D B Γ (unary parser (suc list) (tape i))) :
    D B Γ (programGraph (focusParse i) (suc list) tape) := by
  apply compositionValue parser ![.projection i] (suc list) tape ![tape i] p
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem parseValue (tape : Fin 3 → OTerm α) (p : Program 3) (l : OTerm α)
    (report : D B Γ (programGraph p (suc l) tape)) :
    D B Γ (programGraph (afterPredecessor p) l tape) := by
  have pred : D B Γ (programGraph predOne l ![suc l]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor l
  apply compositionValue predOne (Fin.cons p Fin.elim0) l tape ![suc l] pred
  intro i
  obtain rfl := Fin.eq_zero i
  exact report

private theorem delivered (tape : Fin 3 → OTerm α) (i : Fin 3) (pick : Program 1) (l a b : OTerm α)
    (parse : D B Γ (programGraph (focusParse i) (suc l) tape))
    (focus : D B Γ (programGraph contextFocus (rawCons a b) tape))
    (value : OTerm α) (part : D B Γ (unary pick value (rawCons a b)))
    (check : D B Γ (bit (focusMember i pick) tape)) :
    D B Γ (programGraph scratchMember (suc z) ![l,value]) := by
  have read : D B Γ (programGraph (.composition pick ![contextFocus]) value tape) := by
    apply compositionValue pick ![contextFocus] value tape ![rawCons a b] part
    intro j
    obtain rfl := Fin.eq_zero j
    exact focus
  apply compositionRecover scratchMember ![afterPredecessor (focusParse i),.composition pick ![contextFocus] ]
    (suc z) tape ![l,value] check
  intro j
  exact Fin.cases (parseValue tape (focusParse i) l parse) (Fin.cases read (fun k => Fin.elim0 k)) j

theorem exact_OpenFocusCheckedMembers : OpenFocusCheckedMembers := by
  intro B α Γ i q r ls rs a b l r₀ accepted
  let xs : Fin 3 → OTerm α := ![i,q,r]
  have inputLeft := parseAt xs 1 ls l
  have inputRight := parseAt xs 2 rs r₀
  have cv (p : Program 3) (out : OTerm α) (pReport : D B Γ (programGraph p (suc out) xs)) :
      D B Γ (bit (Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1.nonzeroBit p) xs) :=
    successorBranchIntro p (constantZero 3) (literal 3 1) (suc z) out xs pReport (literalGraph 1 xs)
  have parses : D B Γ (bit focusDecodable xs) :=
    conjunctionAccept _ _ xs (cv (focusParse 1) ls inputLeft) (cv (focusParse 2) rs inputRight)
  have branchRun := successorBranchElim focusDecodable contextFocus
    (branch focusBothMembers (constantZero 3) contextFocus) (rawCons a b) z xs parses accepted
  let good := bit focusBothMembers xs
  have both : D B Γ good := by
    apply byCases good
    · exact ⟨Derivation.hypothesis List.mem_cons_self⟩
    · have failed := conjunctionReject (focusMember 1 cellHead) (focusMember 2 cellTail) xs
        (⟨Derivation.hypothesis List.mem_cons_self⟩ : D B (good.not :: Γ) good.not)
      have impossible := zeroBranchElim focusBothMembers (constantZero 3) contextFocus (rawCons a b) xs
        failed (branchRun.map (fun d => addHyp d good.not))
      obtain ⟨eq⟩ := valueUnique (constantZero 3) (rawCons a b) z xs impossible (constantZeroValue xs)
      exact ⟨Derivation.explosion (sucNeZeroApply eq)⟩
  have focus := successorBranchElim focusBothMembers (constantZero 3) contextFocus (rawCons a b) z xs both branchRun
  obtain ⟨members⟩ := conjunctionRecover (focusMember 1 cellHead) (focusMember 2 cellTail) xs both
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) a b
  obtain ⟨left⟩ := delivered xs 1 cellHead ls a b inputLeft focus a
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight pair)⟩ ⟨Derivation.conjunctionLeft members⟩
  obtain ⟨right⟩ := delivered xs 2 cellTail rs a b inputRight focus b
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩ ⟨Derivation.conjunctionRight members⟩
  exact ⟨focus,⟨Derivation.conjunctionIntroduction left right⟩⟩

#print axioms exact_OpenFocusCheckedMembers

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
