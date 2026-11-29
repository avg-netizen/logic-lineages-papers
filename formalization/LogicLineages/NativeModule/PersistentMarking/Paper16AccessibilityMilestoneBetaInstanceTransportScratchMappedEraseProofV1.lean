module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename binaryInputsRename)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralEquivalenceReflexive)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1 (exact_OpenScratchMapCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1 (exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
  (exact_ScratchEraseCases scratchEraseHitRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
  (exact_MappedEraseAtRawIntro exact_MappedEraseEarlierRaw exact_MappedEraseRawInduction
    mappedEraseAtRawRename mappedEraseBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildProofV1
  (exact_ScratchMappedEraseRebuild)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem mappedHead (F : Program 3)
    (raw arg depth needle rest mappedRaw mappedNeedle mappedRest rebuilt : OTerm α)
    (cell : D B Γ (consGraph raw needle rest))
    (whole : D B Γ (programGraph (scratchMap F) mappedRaw ![raw,arg,depth]))
    (image : D B Γ (programGraph F mappedNeedle ![arg,depth,needle]))
    (restMap : D B Γ (programGraph (scratchMap F) mappedRest ![rest,arg,depth]))
    (rejoin : D B Γ (consGraph rebuilt mappedNeedle mappedRest)) :
    D B Γ (programGraph permutation (suc z) ![mappedRaw,rebuilt]) := by
  have expected := exact_OpenScratchMapCons F B α Γ raw arg depth needle rest
    mappedNeedle mappedRest rebuilt cell image restMap rejoin
  have same := valueUnique (scratchMap F) rebuilt mappedRaw ![raw,arg,depth] expected whole
  exact headTransport permutation (suc z) rebuilt mappedRaw ![rebuilt] same
    (exact_LiteralEquivalenceReflexive B α Γ rebuilt)

set_option maxHeartbeats 600000 in
private theorem mappedTail (F : Program 3)
    (raw arg depth needle rest mappedRaw mappedNeedle mappedRest rebuilt
      head tail subCode subRest : OTerm α)
    (first : D B Γ (consGraph raw head tail))
    (second : D B Γ (consGraph rest head subRest))
    (state : D B Γ (scratchEraseHit tail needle subCode subRest))
    (ih : D B Γ (mappedEraseAtRaw F tail))
    (whole : D B Γ (programGraph (scratchMap F) mappedRaw ![raw,arg,depth]))
    (image : D B Γ (programGraph F mappedNeedle ![arg,depth,needle]))
    (restMap : D B Γ (programGraph (scratchMap F) mappedRest ![rest,arg,depth]))
    (rejoin : D B Γ (consGraph rebuilt mappedNeedle mappedRest)) :
    D B Γ (programGraph permutation (suc z) ![mappedRaw,rebuilt]) := by
  let goal := programGraph permutation (suc z) ![mappedRaw,rebuilt]
  apply exact_ScratchMapConsCases F B α Γ raw arg depth head tail mappedRaw goal first whole
  intro β j Δ firstHead firstTail keep firstImage tailMap firstCell
  have rest' := renameInto restMap j Δ keep
  have second' := renameInto second j Δ keep
  have state' := renameInto state j Δ keep
  have ih' := renameInto ih j Δ keep
  have image' := renameInto image j Δ keep
  have rejoin' := renameInto rejoin j Δ keep
  simp only [programRename,tripleInputsRename] at rest' image'
  simp only [consGraphRename] at second' rejoin'
  rw [scratchEraseHitRename] at state'
  rw [mappedEraseAtRawRename] at ih'
  apply exact_ScratchMapConsCases F B β Δ (rest.relabel j) (arg.relabel j)
    (depth.relabel j) (head.relabel j) (subRest.relabel j) (mappedRest.relabel j)
    (goal.relabel j) second' rest'
  intro γ k Θ secondHead mappedSubRest stay secondImage subRestMap secondCell
  have firstImage' := renameInto firstImage k Θ stay
  have tailMap' := renameInto tailMap k Θ stay
  have needleMap' := renameInto image' k Θ stay
  have state'' := renameInto state' k Θ stay
  have ih'' := renameInto ih' k Θ stay
  have firstCell' := renameInto firstCell k Θ stay
  have rejoin'' := renameInto rejoin' k Θ stay
  simp only [programRename,tripleInputsRename] at firstImage' tailMap' needleMap'
  simp only [consGraphRename] at firstCell' rejoin''
  rw [scratchEraseHitRename] at state''
  rw [mappedEraseAtRawRename] at ih''
  let a := (arg.relabel j).relabel k
  let d := (depth.relabel j).relabel k
  let h := firstHead.relabel k
  let l := firstTail.relabel k
  let m := (mappedNeedle.relabel j).relabel k
  let right := (mappedRest.relabel j).relabel k
  have same := valueUnique F secondHead h ![a,d,(head.relabel j).relabel k]
    secondImage firstImage'
  have retaped : D B Θ (consGraph right h mappedSubRest) :=
    headTransport consCode right secondHead h ![mappedSubRest] same secondCell
  have result := exact_ScratchMappedEraseRebuild F B γ Θ
    ((tail.relabel j).relabel k) ((needle.relabel j).relabel k)
    ((subCode.relabel j).relabel k) ((subRest.relabel j).relabel k)
    a d h m ((mappedRaw.relabel j).relabel k) l right mappedSubRest
    ((rebuilt.relabel j).relabel k) ih'' state'' needleMap' tailMap' subRestMap
    firstCell' retaped rejoin''
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  exact result

set_option maxHeartbeats 600000 in
private theorem step : ScratchMappedEraseStep := by
  intro F B α Γ raw ih
  apply exact_MappedEraseAtRawIntro F raw
  intro β j Δ v keep
  let r := raw.relabel j
  let hypothesis := mappedEraseReports F r (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8)
  let Θ := hypothesis :: Δ
  have active : D B Θ hypothesis := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have smaller := renameInto ih j Θ (fun f mem => List.mem_cons_of_mem _ (keep f mem))
  rw [mappedEraseBelowRawRename] at smaller
  have whole := andLeft (andRight active)
  have image := andLeft (andRight (andRight active))
  have rest := andLeft (andRight (andRight (andRight active)))
  have rebuilt := andRight (andRight (andRight (andRight active)))
  let goal := programGraph permutation (suc z) ![v 5,v 8]
  suffices proof : D B Θ goal by
    obtain ⟨p⟩ := proof
    exact ⟨Derivation.implicationIntroduction p⟩
  apply exact_ScratchEraseCases B β Θ r (v 2) (v 3) (v 4) goal (andLeft active)
  · intro γ k Ξ stay physical
    have whole' := renameInto whole k Ξ stay
    have image' := renameInto image k Ξ stay
    have rest' := renameInto rest k Ξ stay
    have rebuilt' := renameInto rebuilt k Ξ stay
    simp only [graph3Rename] at whole' image' rest'
    simp only [consGraphRename] at rebuilt'
    simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact mappedHead F (r.relabel k) ((v 0).relabel k) ((v 1).relabel k)
      ((v 2).relabel k) ((v 4).relabel k) ((v 5).relabel k) ((v 6).relabel k)
      ((v 7).relabel k) ((v 8).relabel k) physical whole' image' rest' rebuilt'
  · intro γ k Ξ head tail subCode subRest stay first second state
    have earlier := renameInto smaller k Ξ stay
    rw [mappedEraseBelowRawRename] at earlier
    have law := exact_MappedEraseEarlierRaw F (r.relabel k) tail
      (consTailDescent (r.relabel k) head tail first) earlier
    have whole' := renameInto whole k Ξ stay
    have image' := renameInto image k Ξ stay
    have rest' := renameInto rest k Ξ stay
    have rebuilt' := renameInto rebuilt k Ξ stay
    simp only [graph3Rename] at whole' image' rest'
    simp only [consGraphRename] at rebuilt'
    simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact mappedTail F (r.relabel k) ((v 0).relabel k) ((v 1).relabel k)
      ((v 2).relabel k) ((v 4).relabel k) ((v 5).relabel k) ((v 6).relabel k)
      ((v 7).relabel k) ((v 8).relabel k) head tail subCode subRest first second state
      law whole' image' rest' rebuilt'

theorem exact_ScratchMappedErase : ScratchMappedErase :=
  exact_MappedEraseRawInduction step

#print axioms exact_ScratchMappedErase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseProofV1
