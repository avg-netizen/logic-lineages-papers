module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename binaryInputsRename)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountConsAgreementProof (exact_LiteralConsCongruence)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralObserverTransitivity)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1 (scratchEraseHitRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
  (exact_MappedEraseAtRawUse mappedEraseAtRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapProofV1 (exact_ScratchAdjacentConsSwap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildTargetsV1

attribute [local irreducible] programGraph

private theorem applyTail {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (F : Program 3) (tail needle subCode subRest arg depth mappedNeedle mappedTail mappedSubRest newTail : OTerm α)
    (ih : D B Γ (mappedEraseAtRaw F tail))
    (state : D B Γ (scratchEraseHit tail needle subCode subRest))
    (needleMap : D B Γ (programGraph F mappedNeedle ![arg,depth,needle]))
    (tailMap : D B Γ (programGraph (scratchMap F) mappedTail ![tail,arg,depth]))
    (restMap : D B Γ (programGraph (scratchMap F) mappedSubRest ![subRest,arg,depth]))
    (cell : D B Γ (consGraph newTail mappedNeedle mappedSubRest)) :
    D B Γ (programGraph permutation (suc z) ![mappedTail,newTail]) := by
  let v : Fin 9 → OTerm α := ![arg,depth,needle,subCode,subRest,mappedTail,mappedNeedle,mappedSubRest,newTail]
  obtain ⟨law⟩ := exact_MappedEraseAtRawUse F tail v ih
  have reports : D B Γ (mappedEraseReports F tail arg depth needle subCode subRest
      mappedTail mappedNeedle mappedSubRest newTail) :=
    andIntro state (andIntro tailMap (andIntro needleMap (andIntro restMap cell)))
  obtain ⟨active⟩ := reports
  exact ⟨Derivation.implicationElimination law active⟩

set_option maxHeartbeats 480000 in
theorem exact_ScratchMappedEraseRebuild : ScratchMappedEraseRebuild := by
  intro F B α Γ tail needle subCode subRest arg depth mappedHead mappedNeedle
    mappedRaw mappedTail mappedRest mappedSubRest rebuilt ih state needleMap tailMap restMap a b c
  let goal := programGraph permutation (suc z) ![mappedRaw,rebuilt]
  apply programCases consCode ![mappedNeedle,mappedSubRest] goal
  intro β j Δ middle keep tailCell
  simp only [binaryInputsRename] at tailCell
  have ih' := renameInto ih j Δ keep
  have state' := renameInto state j Δ keep
  rw [mappedEraseAtRawRename] at ih'
  rw [scratchEraseHitRename] at state'
  have nMap := renameInto needleMap j Δ keep
  have tMap := renameInto tailMap j Δ keep
  have rMap := renameInto restMap j Δ keep
  simp only [programRename,tripleInputsRename] at nMap tMap rMap
  let h := mappedHead.relabel j
  let n := mappedNeedle.relabel j
  let l := mappedTail.relabel j
  let r := mappedSubRest.relabel j
  have moved := applyTail F (tail.relabel j) (needle.relabel j) (subCode.relabel j) (subRest.relabel j)
    (arg.relabel j) (depth.relabel j) n l r middle ih' state' nMap tMap rMap tailCell
  have a' := renameInto a j Δ keep
  have b' := renameInto b j Δ keep
  have c' := renameInto c j Δ keep
  simp only [consGraphRename] at a' b' c'
  apply programCases consCode ![h,middle] (goal.relabel j)
  intro γ k Θ shifted stay newFirst
  simp only [binaryInputsRename] at newFirst
  have first := renameInto a' k Θ stay
  have rest := renameInto b' k Θ stay
  have second := renameInto c' k Θ stay
  have mid := renameInto tailCell k Θ stay
  have perm := renameInto moved k Θ stay
  simp only [consGraphRename] at first rest second
  simp only [programRename,binaryInputsRename] at mid
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at perm
  let raw' := (mappedRaw.relabel j).relabel k
  let remainder := (mappedRest.relabel j).relabel k
  let result := (rebuilt.relabel j).relabel k
  have lifted := exact_LiteralConsCongruence (h.relabel k) (l.relabel k) (middle.relabel k)
    raw' shifted first newFirst perm
  have swap := exact_ScratchAdjacentConsSwap B γ Θ (h.relabel k) (n.relabel k) (r.relabel k)
    (middle.relabel k) remainder shifted result mid rest newFirst second
  simpa only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel] using
    exact_LiteralObserverTransitivity raw' shifted result lifted swap

#print axioms exact_ScratchMappedEraseRebuild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildProofV1
