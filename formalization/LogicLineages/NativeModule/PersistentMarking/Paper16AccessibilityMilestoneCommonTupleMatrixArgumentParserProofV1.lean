module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry matrixScratchInputs)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenMatrixArgumentParser : OpenMatrixArgumentParser := by
  intro bound B α Γ raw input depth decoded mapped goal parsed column use
  apply programCases (scratchMap (matrixScratchEntry bound)) ![decoded,input,depth] goal
  intro β j Δ scratch keep mapRun
  rw [tripleInputsRename] at mapRun
  have source := renameInto parsed j Δ keep
  rw [parserRename,ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel] at source
  have image := renameInto column j Δ keep
  rw [ID1Completion.InternalControlGraphSupportProof.programRename,tripleInputsRename] at image
  have data : NumberedWindowInternalLiteralRootDispatchOpenProof.D B Δ
      (matrixScratchInputs bound (raw.relabel j) (input.relabel j) (depth.relabel j)
        (decoded.relabel j) (mapped.relabel j)) :=
    ⟨Derivation.conjunctionIntroduction source.some image.some⟩
  have mappedParse := (exact_MatrixScratchParser bound B β Δ (raw.relabel j) (input.relabel j)
    (depth.relabel j) (decoded.relabel j) (mapped.relabel j) scratch data).mp mapRun
  exact use β j Δ scratch keep mappedParse
#print axioms exact_OpenMatrixArgumentParser
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserProofV1
