module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePackedLeastDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePackedLeast (contextOption poolAtSeed)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenScratchCoverage : OpenScratchCoverage := by
  intro C s B α Γ ctx raw contents vertices parsed pool member
  let xs : Fin 3 → OTerm α := ![ctx,z,raw]
  have listed : D B Γ (programGraph contextOption (suc contents) xs) := by
    apply compositionValue parser (fun _ : Fin 1 => .projection 0) (suc contents) xs ![ctx] parsed
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 0 xs
  have context : D B Γ (programGraph contextPresent (suc z) xs) :=
    successorBranchIntro contextOption (constantZero 3) (constantOne 3)
      (suc z) contents xs listed (oneConstantValue xs)
  have owns : D B Γ (programGraph (ownSeed C s) (suc z) xs) := by
    apply compositionValue scratchMember ![poolAtSeed C s,.projection 2] (suc z) xs ![vertices,raw] member
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · apply compositionValue (scratchVertices C s) (fun _ : Fin 1 => .projection 2) vertices xs ![raw] pool
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 2 xs
    · obtain rfl := Fin.eq_zero j
      exact projectionValue 2 xs
  exact conjunctionAccept contextPresent (ownSeed C s) xs context owns

#print axioms exact_OpenScratchCoverage
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchCoverageProofV2
