module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! A positive original count comparison from the empty list forces its
other tape to be empty, by actual head membership and the physical nil row. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationNilProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp formulaCases)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecDecompositionSupportProof (reconstructNonzero)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchQueryCasesProof (queryCases notRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember memberBase memberStep)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageFork exchangeImageGraphRename exchangeImagePairTape exchangeImageUnaryTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem impossibleAtNil (key : OTerm α) (h : D B Γ (memberGraph z key)) :
    D B Γ (⊥ : Formula α) := by
  have nil := nilRecover memberBase memberStep (suc z) ![key] h
  obtain ⟨wrong⟩ := valueUnique memberBase (suc z) z ![key] nil (constantZeroValue ![key])
  exact ⟨sucNeZeroApply wrong⟩

private theorem rightEmpty (left right : OTerm α)
    (nil : D B Γ (eqn left z))
    (perm : D B Γ (programGraph permutation (suc z) ![left,right])) :
    D B Γ (eqn right z) := by
  let E := eqn right z
  apply formulaCases E
  · exact ⟨.hypothesis List.mem_cons_self⟩
  · let Δ := E.not :: Γ
    let queries : Fin 2 → Program 1 := ![headCode,tailCode]
    apply queryCases queries ![right] E
    intro β j ys Θ keep reports
    let a := left.relabel j
    let b := right.relabel j
    have miss : D B Δ E.not := ⟨.hypothesis List.mem_cons_self⟩
    have hn := exchangeImageFork j Θ keep miss
    have h0 := exchangeImageFork j Θ keep (withHyp nil E.not)
    have hp := exchangeImageFork j Θ keep (withHyp perm E.not)
    simp only [E,notRename,eqnRelabel,zRelabel] at hn h0
    simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at hp
    simp only [inputsRename] at reports
    have c := reconstructNonzero b (ys 0) (ys 1) hn (reports 0) (reports 1)
    have member := headMember b (ys 0) (ys 1) (ys 0) c ⟨refl (ys 0)⟩
    have moved := exact_LiteralMemberReverse B β Θ a b (ys 0) hp member
    have impossible := exchangeImagePairTape scratchMember a (ys 0) z (ys 0) (suc z)
      h0 ⟨refl (ys 0)⟩ moved
    exact (impossibleAtNil (ys 0) impossible).map Derivation.explosion

theorem exact_WeightedPermutationNil (weight : Program 1) (left right l r : OTerm α)
    (nil : D B Γ (eqn left z))
    (perm : D B Γ (programGraph permutation (suc z) ![left,right]))
    (ml : D B Γ (unary (denseArgumentFold weight) l left))
    (mr : D B Γ (unary (denseArgumentFold weight) r right)) :
    D B Γ (eqn l r) := by
  let M := denseArgumentFold weight
  have e := rightEmpty left right nil perm
  exact valueUnique M l r ![z]
    (exchangeImageUnaryTape M left z l nil ml)
    (exchangeImageUnaryTape M right z r e mr)

#print axioms exact_WeightedPermutationNil

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseWeightedPermutationNilProofV1
