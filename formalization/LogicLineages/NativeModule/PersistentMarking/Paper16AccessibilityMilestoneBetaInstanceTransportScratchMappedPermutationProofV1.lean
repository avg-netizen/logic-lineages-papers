module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsAgreementProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename binaryInputsRename)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof
  (exact_LiteralEquivalenceReflexive exact_LiteralObserverSymmetry exact_LiteralObserverTransitivity
    exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralCountConsAgreementProof
  (exact_LiteralConsCancellation exact_LiteralConsCongruence)
open NumberedWindowInternalSparseScratchMembership (memberBase memberStep)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
  (exact_ScratchMapNilRead exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1 (scratchEraseHitRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1 (exact_ScratchEraseMemberCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
  (mappedEraseReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseScopeProofV1 (exact_MappedEraseAtRawUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseProofV1 (exact_ScratchMappedErase)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationScopeProofV1
  (exact_MappedPermutationAtRawIntro exact_MappedPermutationAtRawUse exact_MappedPermutationEarlierRaw
    exact_MappedPermutationRawInduction mappedPermutationAtRawRename mappedPermutationBelowRawRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem nilRight (right : OTerm α)
    (known : D B Γ (programGraph permutation (suc z) ![z,right])) :
    D B Γ (eqn right z) := by
  let N := (eqn right z).not
  have bad : D B (N :: Γ) (⊥ : Formula α) := by
    apply exact_OpenScratchNonzeroCases B α _ right (⊥ : Formula α)
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro β j Δ head tail keep cell
    have seen := renameInto (withHyp known N) j Δ keep
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at seen
    have knownHead := headMember (right.relabel j) head tail head cell ⟨refl _⟩
    have contradiction := exact_LiteralMemberReverse B β Δ z (right.relabel j) head seen knownHead
    have positive := nilRecover memberBase memberStep (suc z) ![head] contradiction
    obtain ⟨equal⟩ := valueUnique memberBase (suc z) z ![head] positive (constantZeroValue ![head])
    exact ⟨sucNeZeroApply equal⟩
  obtain ⟨contradiction⟩ := bad
  exact ⟨Derivation.classical contradiction⟩

private theorem mapNil (F : Program 3) (left right arg depth ml mr : OTerm α)
    (empty : D B Γ (eqn left z))
    (compare : D B Γ (programGraph permutation (suc z) ![left,right]))
    (leftMap : D B Γ (programGraph (scratchMap F) ml ![left,arg,depth]))
    (rightMap : D B Γ (programGraph (scratchMap F) mr ![right,arg,depth])) :
    D B Γ (programGraph permutation (suc z) ![ml,mr]) := by
  have zero := nilRight right (headTransport permutation (suc z) left z ![right] empty compare)
  have l := exact_ScratchMapNilRead F B α Γ arg depth ml
    (headTransport (scratchMap F) ml left z ![arg,depth] empty leftMap)
  have r := exact_ScratchMapNilRead F B α Γ arg depth mr
    (headTransport (scratchMap F) mr right z ![arg,depth] zero rightMap)
  have first := headTransport permutation (suc z) z ml ![z] (l.map symm)
    (exact_LiteralEquivalenceReflexive B α Γ z)
  have second := headTransport permutation (suc z) z mr ![ml] (r.map symm)
    (exact_LiteralObserverSymmetry ml z first)
  exact exact_LiteralObserverSymmetry mr ml second

private theorem tailImage (F : Program 3)
    (tail rest arg depth mappedTail mappedRest : OTerm α)
    (ih : D B Γ (mappedPermutationAtRaw F tail))
    (compare : D B Γ (programGraph permutation (suc z) ![tail,rest]))
    (tailMap : D B Γ (programGraph (scratchMap F) mappedTail ![tail,arg,depth]))
    (restMap : D B Γ (programGraph (scratchMap F) mappedRest ![rest,arg,depth])) :
    D B Γ (programGraph permutation (suc z) ![mappedTail,mappedRest]) := by
  obtain ⟨rule⟩ := exact_MappedPermutationAtRawUse F tail ![rest,arg,depth,mappedTail,mappedRest] ih
  have reports : D B Γ (mappedPermutationReports F tail rest arg depth mappedTail mappedRest) :=
    andIntro compare (andIntro tailMap restMap)
  obtain ⟨active⟩ := reports
  exact ⟨Derivation.implicationElimination rule active⟩

private theorem erasedImage (F : Program 3)
    (right arg depth head code rest mappedRight mappedHead mappedRest rebuilt : OTerm α)
    (hit : D B Γ (scratchEraseHit right head code rest))
    (rightMap : D B Γ (programGraph (scratchMap F) mappedRight ![right,arg,depth]))
    (headMap : D B Γ (programGraph F mappedHead ![arg,depth,head]))
    (restMap : D B Γ (programGraph (scratchMap F) mappedRest ![rest,arg,depth]))
    (cell : D B Γ (consGraph rebuilt mappedHead mappedRest)) :
    D B Γ (programGraph permutation (suc z) ![mappedRight,rebuilt]) := by
  obtain ⟨rule⟩ := exact_MappedEraseAtRawUse F right
    ![arg,depth,head,code,rest,mappedRight,mappedHead,mappedRest,rebuilt]
    (exact_ScratchMappedErase F B α Γ right)
  have reports : D B Γ (mappedEraseReports F right arg depth head code rest
      mappedRight mappedHead mappedRest rebuilt) :=
    andIntro hit (andIntro rightMap (andIntro headMap (andIntro restMap cell)))
  obtain ⟨active⟩ := reports
  exact ⟨Derivation.implicationElimination rule active⟩

set_option maxHeartbeats 600000 in
private theorem fromErase (F : Program 3)
    (tail right arg depth head code rest ml mr mappedHead mappedTail : OTerm α)
    (ih : D B Γ (mappedPermutationAtRaw F tail))
    (tailCompare : D B Γ (programGraph permutation (suc z) ![tail,rest]))
    (hit : D B Γ (scratchEraseHit right head code rest))
    (rightMap : D B Γ (programGraph (scratchMap F) mr ![right,arg,depth]))
    (headMap : D B Γ (programGraph F mappedHead ![arg,depth,head]))
    (tailMap : D B Γ (programGraph (scratchMap F) mappedTail ![tail,arg,depth]))
    (leftCell : D B Γ (consGraph ml mappedHead mappedTail)) :
    D B Γ (programGraph permutation (suc z) ![ml,mr]) := by
  let goal := programGraph permutation (suc z) ![ml,mr]
  apply programCases (scratchMap F) ![rest,arg,depth] goal
  intro β j Δ mappedRest keep restMap
  simp only [tripleInputsRename] at restMap
  apply programCases consCode ![mappedHead.relabel j,mappedRest] (goal.relabel j)
  intro γ k Θ rebuilt stay rebuiltCell
  simp only [binaryInputsRename] at rebuiltCell
  let jj := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel jj ∈ Θ := by
    intro f mem
    simpa only [jj,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
      using stay (f.relabel j) (keep f mem)
  have ih' := renameInto ih jj Θ survives
  have compare' := renameInto tailCompare jj Θ survives
  have hit' := renameInto hit jj Θ survives
  have rightMap' := renameInto rightMap jj Θ survives
  have headMap' := renameInto headMap jj Θ survives
  have tailMap' := renameInto tailMap jj Θ survives
  have restMap' := renameInto restMap k Θ stay
  have leftCell' := renameInto leftCell jj Θ survives
  rw [mappedPermutationAtRawRename] at ih'
  rw [scratchEraseHitRename] at hit'
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at compare'
  simp only [programRename,tripleInputsRename] at rightMap' headMap' tailMap'
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at restMap'
  rw [consGraphRename] at leftCell'
  have cons' : D B Θ (consGraph rebuilt (mappedHead.relabel jj) (mappedRest.relabel k)) := by
    let h := mappedHead.relabel jj
    let t := mappedRest.relabel k
    change D B Θ (programGraph consCode rebuilt (Fin.cons h (Fin.cons t Fin.elim0)))
    have tape : (Fin.cons h (Fin.cons t Fin.elim0) : Fin 2 → OTerm γ) = ![h,t] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
    rw [tape]
    simpa only [h,t,jj,Term.relabel_relabel] using rebuiltCell
  let L := ml.relabel jj
  let R := mr.relabel jj
  let H := mappedHead.relabel jj
  let T := mappedTail.relabel jj
  let Rest := mappedRest.relabel k
  let a := arg.relabel jj
  let d := depth.relabel jj
  have tails := tailImage F (tail.relabel jj) (rest.relabel jj) a d T Rest
    ih' compare' tailMap' restMap'
  have lifted := exact_LiteralConsCongruence H T Rest L rebuilt leftCell' cons' tails
  have original := erasedImage F (right.relabel jj) a d (head.relabel jj) (code.relabel jj)
    (rest.relabel jj) R H Rest rebuilt hit' rightMap' headMap' restMap' cons'
  have result := exact_LiteralObserverTransitivity L rebuilt R lifted
    (exact_LiteralObserverSymmetry R rebuilt original)
  simpa only [goal,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition,
    programRename,binaryInputsRename,sucRelabel,zRelabel,jj,L,R,Term.relabel_relabel] using result

set_option maxHeartbeats 640000 in
private theorem mapCons (F : Program 3) (left right arg depth ml mr head tail : OTerm α)
    (cell : D B Γ (consGraph left head tail))
    (ih : D B Γ (mappedPermutationAtRaw F tail))
    (compare : D B Γ (programGraph permutation (suc z) ![left,right]))
    (leftMap : D B Γ (programGraph (scratchMap F) ml ![left,arg,depth]))
    (rightMap : D B Γ (programGraph (scratchMap F) mr ![right,arg,depth])) :
    D B Γ (programGraph permutation (suc z) ![ml,mr]) := by
  let goal := programGraph permutation (suc z) ![ml,mr]
  have found := exact_LiteralMemberReverse B α Γ right left head
    (exact_LiteralObserverSymmetry left right compare)
    (headMember left head tail head cell ⟨refl _⟩)
  apply exact_ScratchMapConsCases F B α Γ left arg depth head tail ml goal cell leftMap
  intro β j Δ mappedHead mappedTail keep headMap tailMap leftCell
  have found' := renameInto found j Δ keep
  rw [NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof.graphRename] at found'
  apply exact_ScratchEraseMemberCases B β Δ (right.relabel j) (head.relabel j) (goal.relabel j) found'
  intro γ k Θ code rest rebuilt stay hit rejoin oldRight
  let jj := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel jj ∈ Θ := by
    intro f mem
    simpa only [jj,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition]
      using stay (f.relabel j) (keep f mem)
  have ih' := renameInto ih jj Θ survives
  have compare' := renameInto compare jj Θ survives
  have cell' := renameInto cell jj Θ survives
  have rightMap' := renameInto rightMap jj Θ survives
  have headMap' := renameInto headMap k Θ stay
  have tailMap' := renameInto tailMap k Θ stay
  have leftCell' := renameInto leftCell k Θ stay
  rw [mappedPermutationAtRawRename] at ih'
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at compare'
  simp only [consGraphRename] at cell'
  simp only [consGraphRename,Term.relabel_relabel] at leftCell'
  simp only [programRename,tripleInputsRename] at rightMap'
  simp only [programRename,tripleInputsRename,Term.relabel_relabel] at headMap' tailMap'
  simp only [Term.relabel_relabel] at hit rejoin oldRight
  let L := left.relabel jj
  let R := right.relabel jj
  let H := head.relabel jj
  let T := tail.relabel jj
  have original := exact_LiteralObserverTransitivity L R rebuilt compare' oldRight
  have tails := exact_LiteralConsCancellation H T rest L rebuilt cell' rejoin original
  have result := fromErase F T R (arg.relabel jj) (depth.relabel jj) H code rest
    (ml.relabel jj) (mr.relabel jj) (mappedHead.relabel k) (mappedTail.relabel k)
    ih' tails hit rightMap' headMap' tailMap' leftCell'
  simpa only [goal,ID1Completion.InternalPositiveUnfoldingSupportProof.formulaRelabelComposition,
    programRename,binaryInputsRename,sucRelabel,zRelabel,jj,Term.relabel_relabel] using result

set_option maxHeartbeats 600000 in
private theorem step : ScratchMappedPermutationStep := by
  intro F B α Γ raw ih
  apply exact_MappedPermutationAtRawIntro F raw
  intro β j Δ v keep
  let r := raw.relabel j
  let A := mappedPermutationReports F r (v 0) (v 1) (v 2) (v 3) (v 4)
  let Θ := A :: Δ
  have active : D B Θ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have earlier := renameInto ih j Θ (fun f mem => List.mem_cons_of_mem _ (keep f mem))
  rw [mappedPermutationBelowRawRename] at earlier
  have compare : D B Θ (programGraph permutation (suc z) ![r,v 0]) := andLeft active
  have leftMap : D B Θ (programGraph (scratchMap F) (v 3) ![r,v 1,v 2]) :=
    andLeft (andRight active)
  have rightMap : D B Θ (programGraph (scratchMap F) (v 4) ![v 0,v 1,v 2]) :=
    andRight (andRight active)
  let goal := programGraph permutation (suc z) ![v 3,v 4]
  suffices proof : D B Θ goal by
    obtain ⟨p⟩ := proof
    exact ⟨Derivation.implicationIntroduction p⟩
  let E := eqn r z
  apply formulaCases E goal
  · exact mapNil F r (v 0) (v 1) (v 2) (v 3) (v 4)
      ⟨Derivation.hypothesis List.mem_cons_self⟩
      (withHyp compare E) (withHyp leftMap E) (withHyp rightMap E)
  · apply exact_OpenScratchNonzeroCases B β _ r goal ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k Ξ head tail stay cell
    have atTail := renameInto (withHyp earlier E.not) k Ξ stay
    rw [mappedPermutationBelowRawRename] at atTail
    have law := exact_MappedPermutationEarlierRaw F (r.relabel k) tail
      (consTailDescent (r.relabel k) head tail cell) atTail
    have compare' := renameInto (withHyp compare E.not) k Ξ stay
    have leftMap' := renameInto (withHyp leftMap E.not) k Ξ stay
    have rightMap' := renameInto (withHyp rightMap E.not) k Ξ stay
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at compare'
    simp only [programRename,tripleInputsRename] at leftMap' rightMap'
    simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
    exact mapCons F (r.relabel k) ((v 0).relabel k) ((v 1).relabel k) ((v 2).relabel k)
      ((v 3).relabel k) ((v 4).relabel k) head tail cell law compare' leftMap' rightMap'

theorem exact_ScratchMappedPermutation : ScratchMappedPermutation := by
  intro F B α Γ left right arg depth ml mr reports
  exact tailImage F left right arg depth ml mr
    (exact_MappedPermutationRawInduction step F B α Γ left)
    (andLeft reports) (andLeft (andRight reports)) (andRight (andRight reports))

#print axioms exact_ScratchMappedPermutation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1
