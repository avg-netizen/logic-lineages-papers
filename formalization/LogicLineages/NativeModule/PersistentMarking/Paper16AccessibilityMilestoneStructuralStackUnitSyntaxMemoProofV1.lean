module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationResultStackCompositionFrameConstructorsProof

/-! Open the original nonauxiliary branch of the selected unit syntax memo.
Frozen target SHA-256 `c44a3767ff9e10e8877e911315c2d6c31dc57bba6fd807f16ac257de908d5d4d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxMemoProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalApplicationResultStackCompositionFrameConstructorsProof (conjunctionRejectLeft)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue successorValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxMeasureStepTargets (certain shapeCheck earlierAt)
open NumberedWindowInternalAuxMeasureOpenDataProof (projection)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalCoverAuxSyntaxTargets (auxSyntax auxSyntaxUpdate auxAccept)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackUnitSyntaxTargetsV2

attribute [local irreducible] programGraph

theorem exact_NonAuxUnitSyntaxIntro : NonAuxUnitSyntaxIntro := by
  intro V TV B α Γ p notAux accepted
  let R := auxSyntaxUpdate V TV
  have inner : G B Γ (auxSyntax V TV) (suc z) ![suc p] := by
    apply programCases (scratchTable (constantZero 2) R) ![p,z,z] _
    intro β j Δ old keep earlier
    let prior := p.relabel j
    let raw := suc prior
    let xs : Fin 4 → OTerm β := ![prior,old,z,z]
    simp only [tripleInputsRename,zRelabel] at earlier
    have no := renameInto notAux j Δ keep
    have good := renameInto accepted j Δ keep
    simp only [valid,unary,programRename,oneRename,sucRelabel,zRelabel] at no good
    have key : G B Δ currentKey raw xs :=
      unaryGraph .succ (.projection 0) raw prior xs (successorValue ![prior]) (projectionValue 0 xs)
    have shape : G B Δ shapeCheck z xs := unaryGraph termShape currentKey z raw xs no key
    have off : G B Δ certain z xs :=
      conjunctionRejectLeft shapeCheck (conjunction (earlierAt 2) (earlierAt 3)) xs shape
    have row : G B Δ R (suc z) xs :=
      zeroBranchIntro certain (unaryAfter V currentKey) (auxAccept TV) (suc z) xs off
        (unaryGraph V currentKey (suc z) raw xs good key)
    have selected := (exact_RawRankStep (constantZero 2) R B β Δ prior old (suc z) earlier).mp row
    simp only [programRename,oneRename,sucRelabel,zRelabel]
    exact (projection R (suc z) raw).mpr selected
  exact normalizeAccept (auxSyntax V TV) ![suc p] inner

#print axioms exact_NonAuxUnitSyntaxIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackUnitSyntaxMemoProofV1
