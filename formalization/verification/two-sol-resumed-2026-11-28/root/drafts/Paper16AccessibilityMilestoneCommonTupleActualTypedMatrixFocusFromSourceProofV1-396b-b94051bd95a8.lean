module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusFromSourceProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV3
open Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusProofV1 (exact_OpenActualTypedMatrixFocus)
open Paper16AccessibilityMilestoneCommonTupleMatrixArgumentParserProofV1 (exact_OpenMatrixArgumentParser)
attribute [local irreducible] programGraph

private structure Facts (bound : Program 3) (Ann : Program 1) (Q : Program 3)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (v : Fin 15 → OTerm α) : Prop where
  parsedL : D B Γ (parserGraph (suc (v 5)) (v 3))
  parsedR : D B Γ (parserGraph (suc (v 6)) (v 4))
  focused : D B Γ (programGraph (typedFocus Ann) (rawCons (v 7) (v 8)) ![v 2,v 3,v 4])
  mappedL : D B Γ (programGraph (matrixArgumentValue bound) (v 9) ![v 0,v 1,v 3])
  mappedR : D B Γ (programGraph (matrixArgumentValue bound) (v 10) ![v 0,v 1,v 4])
  mappedA : D B Γ (programGraph (singletonMatrixValue bound) (suc (v 11)) ![v 0,v 1,v 7])
  mappedB : D B Γ (programGraph (singletonMatrixValue bound) (suc (v 12)) ![v 0,v 1,v 8])
  windowL : D B Γ (windowAt Q (v 13) (v 14) (v 11))
  windowR : D B Γ (windowAt Q (v 13) (v 14) (v 12))

private theorem Facts.move {bound : Program 3} {Ann : Program 1} {Q : Program 3}
    {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)} {v : Fin 15 → OTerm α}
    (f : Facts bound Ann Q B Γ v) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    Facts bound Ann Q B Δ (fun i => (v i).relabel j) := by
  constructor
  · simpa only [parserRename,sucRelabel] using renameInto f.parsedL j Δ keep
  · simpa only [parserRename,sucRelabel] using renameInto f.parsedR j Δ keep
  · simpa only [programRename,tripleInputsRename,rawConsRename] using renameInto f.focused j Δ keep
  · simpa only [programRename,tripleInputsRename] using renameInto f.mappedL j Δ keep
  · simpa only [programRename,tripleInputsRename] using renameInto f.mappedR j Δ keep
  · simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto f.mappedA j Δ keep
  · simpa only [programRename,tripleInputsRename,sucRelabel] using renameInto f.mappedB j Δ keep
  · simpa only [windowRename] using renameInto f.windowL j Δ keep
  · simpa only [windowRename] using renameInto f.windowR j Δ keep

set_option maxHeartbeats 650000 in
theorem exact_OpenActualTypedMatrixFocusFromSource : OpenActualTypedMatrixFocusFromSource := by
  intro S K F Decl DA R TV HV fallback bound s Pl V baseM Q headers B α Γ
    input depth position left right ls rs a b mappedLeft mappedRight ma mb ctx ty
    leftParsed rightParsed focused mappedL mappedR mappedA mappedB leftWindow rightWindow
  let v : Fin 15 → OTerm α := ![input,depth,position,left,right,ls,rs,a,b,mappedLeft,mappedRight,ma,mb,ctx,ty]
  have facts : Facts bound (annType F Decl) Q B Γ v :=
    ⟨leftParsed,rightParsed,focused,mappedL,mappedR,mappedA,mappedB,leftWindow,rightWindow⟩
  apply exact_OpenMatrixArgumentParser bound B α Γ left input depth ls mappedLeft _ leftParsed mappedL
  intro β j Δ ms keep parsedImageL
  let u : Fin 15 → OTerm β := fun i => (v i).relabel j
  have before : Facts bound (annType F Decl) Q B Δ u := Facts.move facts j Δ keep
  apply exact_OpenMatrixArgumentParser bound B β Δ (u 4) (u 0) (u 1) (u 6) (u 10) _ before.parsedR before.mappedR
  intro γ k Ω mt stay parsedImageR
  let z : Fin 15 → OTerm γ := fun i => (u i).relabel k
  have after : Facts bound (annType F Decl) Q B Ω z := Facts.move before k Ω stay
  have leftImage := renameInto parsedImageL k Ω stay
  rw [parserRename,sucRelabel] at leftImage
  have result := exact_OpenActualTypedMatrixFocus S K F Decl DA R TV HV fallback bound headers B γ Ω
    (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10)
    (ms.relabel k) mt (z 11) (z 12) (z 13) (z 14)
    after.parsedL after.parsedR leftImage parsedImageR after.focused after.mappedL after.mappedR
    after.mappedA after.mappedB after.windowL after.windowR
  simpa only [programRename,tripleInputsRename,rawConsRename,z,u,v] using result
#print axioms exact_OpenActualTypedMatrixFocusFromSource
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusFromSourceProofV1
