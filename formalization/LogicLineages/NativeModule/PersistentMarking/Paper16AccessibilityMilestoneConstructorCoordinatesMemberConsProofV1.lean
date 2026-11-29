module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

/-! An actual head equality, or the actual accepted recursive membership. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityGraph)
open ID1Completion.InternalEqualityTestProof (rejectForwardOrder rejectBackwardOrder)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalQuotientComparisonProof (compareView actualOriginalComparison orLeft orRight)
open ID1Completion.InternalRawListRecursionProof (stepCases consForward)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rejectHead (h previous a : OTerm α)
    (failed : Nonempty (Derivation B Γ (equalityGraph z h a))) :
    Nonempty (Derivation B Γ (programGraph headMatches z ![h,previous,a])) := by
  let xs : Fin 3 → OTerm α := ![h,previous,a]
  apply compositionValue equalityTest ![.projection 0,.projection 2] z xs ![h,a] failed
  intro i
  exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 2 xs) (fun j => Fin.elim0 j)) i

private theorem headOrMiss (h previous a : OTerm α) :
    Nonempty (Derivation B Γ (eqn h a ⊔ programGraph headMatches z ![h,previous,a])) := by
  obtain ⟨d⟩ := actualOriginalComparison B α h a
  apply stationaryCases ⟨compareView (weakenClosed d Γ)⟩
  · have forward : Nonempty (Derivation B (ltF h a :: Γ) (ltF h a)) := hyp
    obtain ⟨miss⟩ := rejectHead h previous a (rejectForwardOrder h a forward)
    exact ⟨orRight miss⟩
  · let rest := eqn h a ⊔ ltF a h
    apply stationaryCases (show Nonempty (Derivation B (rest :: Γ) rest) from hyp)
    · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
    · have backward : Nonempty (Derivation B (ltF a h :: rest :: Γ) (ltF a h)) := hyp
      obtain ⟨miss⟩ := rejectHead h previous a (rejectBackwardOrder h a backward)
      exact ⟨orRight miss⟩

theorem exact_ScratchMemberConsCases : ScratchMemberConsCases := by
  intro B α Γ code h t a cell held
  let goal := eqn h a ⊔ memberGraph t a
  have step := consForward memberBase memberStep code h t (suc z) ![a] cell held
  apply stepCases memberBase memberStep (suc z) h t ![a] goal step
  intro β j Δ prev _ tail accepted
  let H := h.relabel j
  let T := t.relabel j
  let A := a.relabel j
  let xs : Fin 3 → OTerm β := ![H,prev,A]
  let absent := programGraph headMatches z xs
  change Nonempty (Derivation B Δ ((eqn h a).relabel j ⊔ (memberGraph t a).relabel j))
  rw [eqnRelabel,graphRename]
  rw [inputsRename] at tail accepted
  simp only [sucRelabel,zRelabel] at accepted
  have choice : Nonempty (Derivation B Δ (eqn H A ⊔ absent)) := headOrMiss H prev A
  apply stationaryCases choice
  · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
  · have miss : Nonempty (Derivation B (absent :: Δ) absent) := hyp
    have out := zeroBranchElim headMatches (.projection 1) (constantOne 3) (suc z) xs miss (wk accepted)
    obtain ⟨equal⟩ := valueUnique (.projection 1) (suc z) prev xs out (projectionValue 1 xs)
    obtain ⟨mem⟩ := outputTransport scratchMember prev (suc z) ![T,A] ⟨symm equal⟩ (wk tail)
    exact ⟨orRight mem⟩

#print axioms exact_ScratchMemberConsCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
