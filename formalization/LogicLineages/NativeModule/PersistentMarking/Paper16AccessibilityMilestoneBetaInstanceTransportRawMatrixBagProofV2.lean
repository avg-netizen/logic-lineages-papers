module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename tripleInputsRename)
open NumberedWindowInternalLiteralCount (permutation)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1 (exact_ScratchMappedPermutation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
  (matrixScratchInputs matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV2

attribute [local irreducible] programGraph

set_option maxHeartbeats 560000 in
theorem exact_RawMatrixBagTransport : RawMatrixBagTransport := by
  intro bound B α Γ input depth beforeLeft beforeRight scratchLeft scratchRight
    afterLeft afterRight goal left right permutationSeen finish
  let F := matrixScratchEntry bound
  let C := scratchMap F
  apply programCases C ![scratchLeft,input,depth] goal
  intro β j Δ imageLeft keep leftMap
  simp only [tripleInputsRename] at leftMap
  apply programCases C ![scratchRight.relabel j,input.relabel j,depth.relabel j] (goal.relabel j)
  intro γ k Θ imageRight stay rightMap
  simp only [tripleInputsRename,Term.relabel_relabel] at rightMap
  let n := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay (f.relabel j) (keep f mem)
  have sourceL := renameInto (andLeft left) n Θ survives
  have sourceR := renameInto (andLeft right) n Θ survives
  simp only [parserRename,sucRelabel] at sourceL sourceR
  have rawL := renameInto (andRight left) n Θ survives
  have rawR := renameInto (andRight right) n Θ survives
  simp only [ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof.graph3Rename] at rawL rawR
  have original := renameInto permutationSeen n Θ survives
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at original
  have leftMap' := renameInto leftMap k Θ stay
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at leftMap'
  let input' := input.relabel n
  let depth' := depth.relabel n
  let sl := scratchLeft.relabel n
  let sr := scratchRight.relabel n
  let l := imageLeft.relabel k
  let r := imageRight
  have parseL := (exact_MatrixScratchParser bound B γ Θ (beforeLeft.relabel n)
    input' depth' sl (afterLeft.relabel n) l (andIntro sourceL rawL)).1 leftMap'
  have parseR := (exact_MatrixScratchParser bound B γ Θ (beforeRight.relabel n)
    input' depth' sr (afterRight.relabel n) r (andIntro sourceR rawR)).1 rightMap
  have observed := exact_ScratchMappedPermutation F B γ Θ sl sr input' depth' l r
    (andIntro original (andIntro leftMap' rightMap))
  rw [formulaRelabelComposition]
  exact finish γ n Θ l r survives parseL parseR observed

#print axioms exact_RawMatrixBagTransport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagProofV2
