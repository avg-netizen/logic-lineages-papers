module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 `f91bf459a7d61ec7abf4eea1f3cefa0ea24dfe8fa4df6c998173d53d81ba76bd`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1 (exact_ScratchEraseMemberCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1 (exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1 (exact_ScratchMappedPermutation)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveTernary (P : Program 3) (v a b c : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (result : D B Γ (programGraph P v ![a,b,c])) :
    D B Δ (programGraph P (v.relabel j) ![a.relabel j,b.relabel j,c.relabel j]) := by
  simpa only [programRename,tripleInputsRename] using renameInto result j Δ keep

private theorem movePermutation (a b : OTerm α)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (h : D B Γ (programGraph permutation (suc z) ![a,b])) :
    D B Δ (programGraph permutation (suc z) ![a.relabel j,b.relabel j]) := by
  simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto h j Δ keep

private theorem memberOfCons (F : Program 3) (arg depth source mapped picked image rest rebuilt : OTerm α)
    (world : D B Γ (programGraph permutation (suc z) ![source,rebuilt]))
    (made : D B Γ (consGraph rebuilt picked rest))
    (mapAll : D B Γ (programGraph (scratchMap F) mapped ![source,arg,depth]))
    (mapNeedle : D B Γ (programGraph F image ![arg,depth,picked])) :
    D B Γ (memberGraph mapped image) := by
  apply programCases (scratchMap F) ![rebuilt,arg,depth] (memberGraph mapped image)
  intro β j Δ result keep mappedRebuild
  let p := picked.relabel j
  let r := rest.relabel j
  let a := arg.relabel j
  let d := depth.relabel j
  let l := source.relabel j
  let t := mapped.relabel j
  let h := image.relabel j
  let s := rebuilt.relabel j
  simp only [tripleInputsRename] at mappedRebuild
  have rebuiltCell := renameInto made j Δ keep
  rw [consGraphRename] at rebuiltCell
  have maps := moveTernary (scratchMap F) mapped source arg depth j Δ keep mapAll
  have img := moveTernary F image arg depth picked j Δ keep mapNeedle
  have swapped := movePermutation source rebuilt j Δ keep world
  have perm : D B Δ (programGraph permutation (suc z) ![t,result]) :=
    exact_ScratchMappedPermutation F B β Δ l s a d t result (andI swapped (andI maps mappedRebuild))
  rw [graphRename]
  apply exact_ScratchMapConsCases F B β Δ s a d p r result (memberGraph t h) rebuiltCell mappedRebuild
  intro γ k Θ mappedHead mappedTail stay observed _ cell
  have img' := moveTernary F h a d p k Θ stay img
  have eq := valueUnique F mappedHead (h.relabel k) ![a.relabel k,d.relabel k,p.relabel k] observed img'
  have moved := headMember (result.relabel k) mappedHead mappedTail (h.relabel k) cell (eq.map symm)
  rw [graphRename]
  exact exact_LiteralMemberReverse B γ Θ (t.relabel k) (result.relabel k) (h.relabel k)
    (movePermutation t result k Θ stay perm) moved

theorem exact_OpenScratchMapMemberImage : OpenScratchMapMemberImage := by
  intro F B α Γ arg depth source mapped picked image original all chosen
  apply exact_ScratchEraseMemberCases B α Γ source picked (memberGraph mapped image) original
  intro β j Δ _ rest rebuilt keep _ cell perm
  rw [graphRename]
  exact memberOfCons F (arg.relabel j) (depth.relabel j) (source.relabel j) (mapped.relabel j)
    (picked.relabel j) (image.relabel j) rest rebuilt perm cell
    (moveTernary (scratchMap F) mapped source arg depth j Δ keep all)
    (moveTernary F image arg depth picked j Δ keep chosen)

#print axioms exact_OpenScratchMapMemberImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1
