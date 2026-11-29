module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaMixedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageMatrixProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Use the real pushed image without manufacturing a second installed
beta call. The literal-argument class comparison remains explicit.
Frozen target SHA-256 `87dd1e8ed20e28db228374e96364cc023f8261dabb053a6bd1cff95a92c1b8c8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaMixedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename rawConsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageBoundProofV1 (exact_OpenSingletonStackBoundTransfer)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageMatrixProofV1 (exact_OpenSingletonMatrixTransfer)
open Paper16AccessibilityMilestoneSharedExchangeBetaMixedTargetsV1
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1 (exact_OpenLexicalFrameImageEdge)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1 (exact_LexicalStackFrameIntro)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
  (exact_OpenJoinedStructuralFilteredLeast)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1
  (exact_CheckedFrameNil exact_CheckedFramePush)

attribute [local irreducible] programGraph

set_option maxHeartbeats 750000 in
theorem exact_OpenSingletonBetaMatrixLeast : OpenSingletonBetaMatrixLeast := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    decl headers B α Γ ctx parsed dom cod address arg a b left right selected
    parse scalar addr picked valid edge leftBeta rightBeta old
  let entries := betaStackEntries dom address
  let src := rawCons dom ctx
  have frame := exact_CheckedFramePush i B α Γ ctx ctx z dom address arg scalar addr
    (exact_CheckedFrameNil i B α Γ ctx)
  have context := exact_LexicalStackFrameIntro i B α Γ entries src ctx frame
  have headersVa := exact_UnitAuxSyntaxHeaders V TV headers
  have binding := exact_OpenSingletonStackBoundTransfer Va headersVa B α Γ dom address arg picked valid
  have leftMatrix := exact_OpenSingletonMatrixTransfer (boundInstance H) (stackMatrixBound H)
    B α Γ arg entries z a (suc left) binding leftBeta
  have rightMatrix := exact_OpenSingletonMatrixTransfer (boundInstance H) (stackMatrixBound H)
    B α Γ arg entries z b (suc right) binding rightBeta
  have relation := exact_OpenLexicalFrameImageEdge S K F Decl DA R TV HV fallback decl headers
    B α Γ entries z src ctx cod a b left right parsed context parse edge leftMatrix rightMatrix
  let equal := eqn left right
  let exchanged := acceptEdge E ctx cod left right
  have extend (A : Formula α) := old.map (fun h => addHyp h A)
  have whenEqual := inputsTransport L (suc selected) ![ctx,cod,left] ![ctx,cod,right]
    (fun k => Fin.cases ⟨refl ctx⟩
      (Fin.cases ⟨refl cod⟩
        (Fin.cases ⟨Derivation.hypothesis (Gamma := equal :: Γ) List.mem_cons_self⟩ (fun i => Fin.elim0 i))) k)
    (extend equal)
  have whenExchange := exact_OpenJoinedStructuralFilteredLeast s Pex base Tg V TV fallback
    B α (exchanged :: Γ) ctx cod left right selected
    ⟨Derivation.hypothesis List.mem_cons_self⟩ (extend exchanged)
  obtain ⟨disj⟩ := relation
  obtain ⟨same⟩ := whenEqual
  obtain ⟨different⟩ := whenExchange
  exact ⟨disjunctionElimination disj (.implicationIntroduction same) (.implicationIntroduction different)⟩

set_option maxHeartbeats 650000 in
theorem exact_OpenInstalledBetaMixedLeast : OpenInstalledBetaMixedLeast := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx parsed dom cod address literal canonical a b original pushed selected
    parse scalar addr picked valid typedLiteral typedCanonical argEdge typedA typedB bodyEdge
    observed pushedRun least align
  let goal := programGraph L (suc selected) ![ctx,cod,pushed]
  change Nonempty (Derivation B Γ goal)
  apply align typedLiteral typedCanonical argEdge typedA observed least goal
  intro β j Δ canonicalImage keep image stableLeast
  have parser := renameInto parse j Δ keep
  have addressScalar := renameInto scalar j Δ keep
  have addressReport := renameInto addr j Δ keep
  have rawArg := renameInto picked j Δ keep
  have validArg := renameInto valid j Δ keep
  have edge := renameInto bodyEdge j Δ keep
  have stackImage := renameInto pushedRun j Δ keep
  simp only [parserGraph,programRename,inputsRename,sucRelabel] at parser
  simp only [programRename,oneRename,sucRelabel,zRelabel] at addressScalar rawArg validArg
  simp only [addressReportRename] at addressReport
  simp only [edgeRename,rawConsRename] at edge
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at stackImage
  simp only [goal,programRename,tripleInputsRename,sucRelabel]
  exact exact_OpenSingletonBetaMatrixLeast S K F Decl DA R TV HV fallback decl headers B β Δ
    (ctx.relabel j) (parsed.relabel j) (dom.relabel j) (cod.relabel j) (address.relabel j)
    (canonical.relabel j) (a.relabel j) (b.relabel j) canonicalImage (pushed.relabel j)
    (selected.relabel j) parser addressScalar addressReport rawArg validArg edge image stackImage stableLeast

#print axioms exact_OpenSingletonBetaMatrixLeast
#print axioms exact_OpenInstalledBetaMixedLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaMixedProofV1
