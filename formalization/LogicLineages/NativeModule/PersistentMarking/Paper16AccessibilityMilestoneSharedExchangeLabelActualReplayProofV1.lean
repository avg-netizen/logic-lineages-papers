module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 `d9551c5eeedb8914cda5d52063106cd9aaab159ccd91d93cb25e407d47e3cf94`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRename)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput markPayload lowerPayload)
open Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1
  (exact_OpenForwardMarkFields exact_OpenForwardLowerFields)
open Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1 (exact_OpenForwardLabelRawBranches)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageProofV1 (exact_OpenTransparentLabelMatrixRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1 (exact_OpenCommonMarkReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1 (exact_OpenCommonLowerReattachment)

attribute [local irreducible] programGraph typedStrictDualRaw
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem markWitnessRename (k : OTerm α) (j : α → β) :
    (rootWitnessTerm (markPayload k)).relabel j = rootWitnessTerm (markPayload (k.relabel j)) := by
  simp only [rootWitnessTerm,markPayload,rawConsRename,packedBodyRename,zRelabel,List.map_cons,List.map_nil]

private theorem lowerWitnessRename (j : α → β) :
    (rootWitnessTerm (lowerPayload : OTerm α)).relabel j = (rootWitnessTerm lowerPayload : OTerm β) := by
  simp only [rootWitnessTerm,lowerPayload,rawConsRename,zRelabel,sucRelabel]

private theorem renamedWindow (W : Program 3) (ctx ty q : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (h : D B Γ (windowAt W ctx ty q)) : D B Δ (windowAt W (ctx.relabel j) (ty.relabel j) (q.relabel j)) := by
  change D B Γ (windowGraph W ctx ty q) at h
  change D B Δ (windowGraph W (ctx.relabel j) (ty.relabel j) (q.relabel j))
  simpa only [windowRename] using renameInto h j Δ keep

private theorem endpointBundle (s : Settings) (base : Program 2) (T V TV M : Program 1)
    (ctx ty p q : OTerm α)
    (left : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty p))
    (right : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty q)) :
    let C := measuredStrictCover V TV M
    let Va := unitAuxSyntax V TV
    LabelEndpointReports B Γ Va (coveredMemoWindow C s base T Va) (strictSealedWindow C s base T) ctx ty p q := by
  intro C Va
  obtain ⟨as,ac⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty p).mp left
  obtain ⟨bs,bc⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty q).mp right
  have a := exact_OpenCoveredMemoObservations C s base T Va ctx ty p ac
  have b := exact_OpenCoveredMemoObservations C s base T Va ctx ty q bc
  exact ⟨a.map Derivation.conjunctionRight,b.map Derivation.conjunctionRight,ac,bc,as,bs⟩

set_option maxHeartbeats 1100000 in
theorem exact_OpenActualLabelMatrixReplay : OpenActualLabelMatrixReplay := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s P Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old wrapped declaration headers installedMark installedLower
    M B α Γ input depth sourceCtx targetCtx ty q w r left right stamp accepted src dst leftQ rightQ
  have raw := exact_OpenForwardLabelRawBranches C s _ Va Tg Tg U base base leaves
    B α Γ sourceCtx ty q w r stamp accepted
  constructor
  · intro witness
    let targetWitness := rootWitnessTerm (markPayload stamp)
    let goal := programGraph wrapped (suc z) ![targetCtx,ty,left,targetWitness,right]
    apply exact_OpenForwardMarkFields Va Decl origin leaves installedMark B α Γ q r stamp goal (raw.1 witness)
    intro β j Δ head stored bs keep sourceEq targetEq declared
    let inp := input.relabel j
    let dep := depth.relabel j
    let ctx := targetCtx.relabel j
    let t := ty.relabel j
    let l := left.relabel j
    let r' := right.relabel j
    let k := stamp.relabel j
    let w' := rootWitnessTerm (markPayload k)
    have sr := renameInto src j Δ keep
    have ds := renameInto dst j Δ keep
    simp only [matrixColumnReportRename] at sr ds
    have leftMatrix := exchangeImageColumnTape true M inp dep (q.relabel j) (markInput head bs)
      l sourceEq sr
    have rightMatrix := exchangeImageColumnTape true M inp dep (r.relabel j) (labelOutput head stored k bs z)
      r' targetEq ds
    have bundle := endpointBundle s base Tg V TV baseM ctx t l r'
      (renamedWindow Q targetCtx ty left j Δ keep leftQ)
      (renamedWindow Q targetCtx ty right j Δ keep rightQ)
    have replay : G B Δ old (suc z) ![ctx,t,l,w',r'] :=
      (exact_OpenTransparentLabelMatrixRaw C s _ Decl Va Tg Tg U base base origin leaves
        installedMark installedLower M B β Δ inp dep ctx t head stored k bs z l r').1
        declared leftMatrix rightMatrix bundle
    have attached : G B Δ wrapped (suc z) ![ctx,t,l,w',r'] :=
      exact_OpenCommonMarkReattachment S K F Decl DA R TV HV fallback leaves Hraw declaration headers
        B β Δ ctx t l w' r' k ⟨refl _⟩ replay
    simpa only [goal,targetWitness,w',k,ctx,t,l,r',programRename,fiveInputsRename,sucRelabel,zRelabel,markWitnessRename]
      using attached
  · intro witness
    let targetWitness : OTerm α := rootWitnessTerm lowerPayload
    let goal := programGraph wrapped (suc z) ![targetCtx,ty,left,targetWitness,right]
    apply exact_OpenForwardLowerFields Va Decl origin leaves installedLower B α Γ q r goal (raw.2 witness)
    intro β j Δ head stored k bs es keep sourceEq targetEq
    let inp := input.relabel j
    let dep := depth.relabel j
    let ctx := targetCtx.relabel j
    let t := ty.relabel j
    let l := left.relabel j
    let r' := right.relabel j
    let w' : OTerm β := rootWitnessTerm lowerPayload
    have sr := renameInto src j Δ keep
    have ds := renameInto dst j Δ keep
    simp only [matrixColumnReportRename] at sr ds
    have leftMatrix := exchangeImageColumnTape true M inp dep (q.relabel j) (labelOutput head stored (suc k) bs es)
      l sourceEq sr
    have rightMatrix := exchangeImageColumnTape true M inp dep (r.relabel j) (labelOutput head stored k bs es)
      r' targetEq ds
    have bundle := endpointBundle s base Tg V TV baseM ctx t l r'
      (renamedWindow Q targetCtx ty left j Δ keep leftQ)
      (renamedWindow Q targetCtx ty right j Δ keep rightQ)
    have replay : G B Δ old (suc z) ![ctx,t,l,w',r'] :=
      (exact_OpenTransparentLabelMatrixRaw C s _ Decl Va Tg Tg U base base origin leaves
        installedMark installedLower M B β Δ inp dep ctx t head stored k bs es l r').2
        leftMatrix rightMatrix bundle
    have attached : G B Δ wrapped (suc z) ![ctx,t,l,w',r'] :=
      exact_OpenCommonLowerReattachment S K F Decl DA R TV HV fallback leaves Hraw declaration headers
        B β Δ ctx t l w' r' ⟨refl _⟩ replay
    simpa only [goal,targetWitness,w',ctx,t,l,r',programRename,fiveInputsRename,sucRelabel,zRelabel,lowerWitnessRename]
      using attached

#print axioms exact_OpenActualLabelMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelActualReplayProofV1
