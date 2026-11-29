module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof

/-! Frozen3b677038b9c5ab712caaef199b1d153f8a85b45cb6f93c7669ac3cbd65135fd1.
Both successful parsers and actual selected members pay the installed guard. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusCheckedIntroProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne afterPredecessor)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z rawCons)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parseAt (xs : Fin 3 → OTerm α) (i : Fin 3) (list : OTerm α)
    (held : D B Γ (unary parser (suc list) (xs i))) :
    D B Γ (programGraph (focusParse i) (suc list) xs) := by
  apply compositionValue parser ![.projection i] (suc list) xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs
private theorem parseValue (p : Program 3) (list : OTerm α) (xs : Fin 3 → OTerm α)
    (held : D B Γ (programGraph p (suc list) xs)) :
    D B Γ (programGraph (afterPredecessor p) list xs) := by
  have pred : D B Γ (programGraph predOne list ![suc list]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor list
  apply compositionValue predOne (Fin.cons p Fin.elim0) list xs ![suc list] pred
  intro j
  obtain rfl := Fin.eq_zero j
  exact held
private theorem selectedMember (xs : Fin 3 → OTerm α) (i : Fin 3) (pick : Program 1)
    (list a b value : OTerm α)
    (parse : D B Γ (programGraph (focusParse i) (suc list) xs))
    (focus : D B Γ (programGraph contextFocus (rawCons a b) xs))
    (part : D B Γ (unary pick value (rawCons a b))) (member : D B Γ (memberGraph list value)) :
    D B Γ (bit (focusMember i pick) xs) := by
  have field : D B Γ (programGraph (.composition pick ![contextFocus]) value xs) := by
    apply compositionValue pick ![contextFocus] value xs ![rawCons a b] part
    intro j
    obtain rfl := Fin.eq_zero j
    exact focus
  apply compositionValue scratchMember ![afterPredecessor (focusParse i),.composition pick ![contextFocus] ]
    (suc z) xs ![list,value] member
  intro j
  exact Fin.cases (parseValue (focusParse i) list xs parse)
    (Fin.cases field (fun k => Fin.elim0 k)) j

theorem exact_OpenFocusCheckedIntro : OpenFocusCheckedIntro := by
  intro B α Γ position left right ls rs a b leftParse rightParse leftMember rightMember focus
  let xs : Fin 3 → OTerm α := ![position,left,right]
  have l := parseAt xs 1 ls leftParse
  have r := parseAt xs 2 rs rightParse
  have nonzero (p : Program 3) (list : OTerm α) (report : D B Γ (programGraph p (suc list) xs)) :
      D B Γ (bit (nonzeroBit p) xs) :=
    successorBranchIntro p (constantZero 3) (literal 3 1) (suc z) list xs report (literalGraph 1 xs)
  have decodable : D B Γ (bit focusDecodable xs) :=
    conjunctionAccept _ _ xs (nonzero (focusParse 1) ls l) (nonzero (focusParse 2) rs r)
  obtain ⟨pair⟩ := canonicalCell (body := B) (Γ := Γ) a b
  have members : D B Γ (bit focusBothMembers xs) :=
    conjunctionAccept _ _ xs
      (selectedMember xs 1 cellHead ls a b a l focus
        ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight pair)⟩ leftMember)
      (selectedMember xs 2 cellTail rs a b b r focus
        ⟨Derivation.conjunctionRight (Derivation.conjunctionRight pair)⟩ rightMember)
  have checked : D B Γ (programGraph (branch focusBothMembers (constantZero 3) contextFocus) (rawCons a b) xs) :=
    successorBranchIntro focusBothMembers (constantZero 3) contextFocus (rawCons a b) z xs members focus
  exact successorBranchIntro focusDecodable contextFocus
    (branch focusBothMembers (constantZero 3) contextFocus) (rawCons a b) z xs decodable checked
#print axioms exact_OpenFocusCheckedIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusCheckedIntroProofV1
