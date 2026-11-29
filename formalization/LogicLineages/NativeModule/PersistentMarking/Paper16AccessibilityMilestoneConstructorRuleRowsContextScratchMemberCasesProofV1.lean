module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalControlGraphSupportProof
  (headTransport compositionValue projectionValue valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private abbrev D (f : Formula α) := Nonempty (Derivation B Γ f)

private theorem nilMember (scratch key : OTerm α) (zero : D (B := B) (Γ := Γ) (eqn scratch z))
    (member : D (B := B) (Γ := Γ) (memberGraph scratch key)) :
    D (B := B) (Γ := Γ) (⊥ : Formula α) := by
  have empty : D (B := B) (Γ := Γ) (programGraph scratchMember z ![z,key]) :=
    nilValue memberBase memberStep z ![key] (constantZeroValue ![key])
  have seen := headTransport scratchMember (suc z) scratch z (Fin.cons key Fin.elim0) zero member
  obtain ⟨absurd⟩ := valueUnique scratchMember (suc z) z ![z,key] seen empty
  exact ⟨sucNeZeroApply absurd⟩

private theorem tailOnMiss (h previous key : OTerm α)
    (absent : D (B := B) (Γ := Γ) (eqn h key).not) :
    D (B := B) (Γ := Γ) (programGraph memberStep previous ![h,previous,key]) := by
  let xs : Fin 3 → OTerm α := ![h,previous,key]
  have head : D (B := B) (Γ := Γ) (programGraph headMatches z xs) := by
    apply compositionValue equalityTest (![.projection 0,.projection 2] : Fin 2 → Program 3)
      z xs ![h,key] (equalityReject h key absent)
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 2 xs) (fun j => Fin.elim0 j)) i
  exact zeroBranchIntro headMatches (.projection 1) (constantOne 3) previous xs head (projectionValue 1 xs)

private theorem consMember (scratch head tail key : OTerm α) (goal : Formula α)
    (cell : D (B := B) (Γ := Γ) (consGraph scratch head tail))
    (held : D (B := B) (Γ := Γ) (memberGraph scratch key))
    (useHead : D (B := B) (Γ := Γ) ((eqn head key).imp goal))
    (useTail : D (B := B) (Γ := Γ) ((memberGraph tail key).imp goal)) :
    D (B := B) (Γ := Γ) goal := by
  let test := eqn head key
  apply byCases test goal
  · obtain ⟨use⟩ := addOne test useHead
    exact ⟨Derivation.implicationElimination use (Derivation.hypothesis List.mem_cons_self)⟩
  · apply programCases scratchMember ![tail,key] goal
    intro β j Δ previous keep prior
    rw [binaryInputsRename] at prior
    have cell' := renameInto (addOne test.not cell) j Δ keep
    have held' := renameInto (addOne test.not held) j Δ keep
    rw [consGraphRename] at cell'
    rw [graphRename] at held'
    have notEqual : Nonempty (Derivation B Δ (eqn (head.relabel j) (key.relabel j)).not) := by
      have seen : Nonempty (Derivation B Δ (test.relabel j).not) :=
        ⟨Derivation.hypothesis (keep test.not List.mem_cons_self)⟩
      simpa only [test,eqnRelabel] using seen
    let h := head.relabel j
    let t := tail.relabel j
    let k := key.relabel j
    let s := scratch.relabel j
    have calculated : Nonempty (Derivation B Δ (programGraph scratchMember previous ![s,k])) :=
      consValue memberBase memberStep s h t previous previous ![k] cell' prior (tailOnMiss h previous k notEqual)
    have unit := valueUnique scratchMember previous (suc z) ![s,k] calculated held'
    obtain ⟨tailReport⟩ := outputTransport scratchMember previous (suc z) ![t,k] unit prior
    have next := renameInto (addOne test.not useTail) j Δ keep
    change Nonempty (Derivation B Δ (((memberGraph tail key).relabel j).imp (goal.relabel j))) at next
    rw [graphRename] at next
    obtain ⟨use⟩ := next
    exact ⟨Derivation.implicationElimination use tailReport⟩

theorem exact_OpenScratchMemberCases : OpenScratchMemberCases := by
  intro B α Γ
  exact ⟨nilMember,consMember⟩

#print axioms exact_OpenScratchMemberCases
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1
