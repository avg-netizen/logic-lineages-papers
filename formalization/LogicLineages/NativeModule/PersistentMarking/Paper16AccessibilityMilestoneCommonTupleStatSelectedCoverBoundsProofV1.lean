module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnObserverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target 216b33d817a9ad008dda33b9d74e058b563e05a8fad85346a63d809efe85c558. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralLeastOnObserverProof (exact_OpenLiteralSelectedObserverOn)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenCoverageFromLeastOn)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (unaryObserver exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePackedLeast (poolAtSeed)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1 (exact_OpenScratchMemberBound)
open Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsTargetsV1

attribute [local irreducible] programGraph

private theorem scratchPreserves (C : Program 3) (E : Program 4) (s : Settings)
    (cover : KeepsCover C s E) : Preserves E (unaryObserver (scratchVertices C s)) := by
  intro B α Γ ctx ty q r value edge initial
  let P := scratchVertices C s
  have original := exact_OpenUnaryObserverElim P ctx ty q value initial
  apply programCases P ![r] _
  intro β j Δ out keep found
  rw [observeRename]
  rw [unaryInputsRename] at found
  have moved := renameInto edge j Δ keep
  rw [edgeRename] at moved
  have first := renameInto original j Δ keep
  rw [unaryRename] at first
  have same := cover B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j)
    (value.relabel j) out moved first found
  exact exact_OpenUnaryObserverIntro P (ctx.relabel j) (ty.relabel j) (r.relabel j) (value.relabel j)
    (outputTransport P out (value.relabel j) ![r.relabel j] (same.map symm) found)

theorem exact_OpenSelectedCoverReport : OpenSelectedCoverReport := by
  intro C E s stable B α Γ ctx ty seed selected cover least original
  let P := scratchVertices C s
  exact exact_OpenUnaryObserverElim P ctx ty selected cover
    (exact_OpenLiteralSelectedObserverOn C E s (unaryObserver P) (scratchPreserves C E s stable)
      ctx ty seed selected cover least (exact_OpenUnaryObserverIntro P ctx ty seed cover original))

private theorem seedOccurs {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (C : Program 3) (E : Program 4) (s : Settings) (ctx ty seed selected cover : OTerm α)
    (least : D B Γ (leastOnGraph C E s ctx ty seed selected))
    (observed : D B Γ (unary (scratchVertices C s) cover seed)) :
    D B Γ (memberGraph cover seed) := by
  have coverage := exact_OpenCoverageFromLeastOn C E s ctx ty seed selected least
  obtain ⟨facts⟩ := conjunctionRecover contextPresent (ownSeed C s) ![ctx,z,seed] coverage
  have own : D B Γ (programGraph (ownSeed C s) (suc z) ![ctx,z,seed]) :=
    ⟨Derivation.conjunctionRight facts⟩
  apply compositionRecover scratchMember ![poolAtSeed C s,.projection 2] (suc z)
    ![ctx,z,seed] ![cover,seed] own
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · apply compositionValue (scratchVertices C s) (fun _ : Fin 1 => .projection 2) cover
      ![ctx,z,seed] ![seed] observed
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 2 ![ctx,z,seed]
  · obtain rfl := Fin.eq_zero k
    exact projectionValue 2 ![ctx,z,seed]

theorem exact_OpenSelectedCoverSeedBound : OpenSelectedCoverSeedBound := by
  intro C E s stable B α Γ ctx ty seed selected cover least actual
  apply programCases (scratchVertices C s) ![seed] (ltF seed cover)
  intro β j Δ found keep original
  rw [unaryInputsRename] at original
  rw [orderRename]
  have least' := renameInto least j Δ keep
  rw [leastOnRename] at least'
  have actual' := renameInto actual j Δ keep
  rw [unaryRename] at actual'
  have mapped := exact_OpenSelectedCoverReport C E s stable B β Δ (ctx.relabel j) (ty.relabel j)
    (seed.relabel j) (selected.relabel j) found least' original
  have equality := valueUnique (scratchVertices C s) found (cover.relabel j) ![selected.relabel j]
    mapped actual'
  have occurs := seedOccurs C E s (ctx.relabel j) (ty.relabel j) (seed.relabel j)
    (selected.relabel j) found least' original
  obtain ⟨bounded⟩ := exact_OpenScratchMemberBound B β Δ found (seed.relabel j) occurs
  obtain ⟨equality⟩ := equality
  exact ⟨orderRight _ equality bounded⟩
#print axioms exact_OpenSelectedCoverReport
#print axioms exact_OpenSelectedCoverSeedBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsProofV1
