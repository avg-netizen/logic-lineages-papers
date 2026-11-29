module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen 820ac0c6. Open the same executable positive tag 4; both
source auxiliary filters retain the literal tape. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf rawStatMarkCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf physicalStatRankMask)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (rawStatShapeCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem openAux (p : Program 3) (q payload r : OTerm α)
    (valid : D B Γ (programGraph (branch sourceIsAux p (constantZero 3)) (suc z) ![q,payload,r])) :
    D B Γ (programGraph p (suc z) ![q,payload,r]) := by
  apply optionGraphCases sourceIsAux ![q,payload,r] (programGraph p (suc z) ![q,payload,r])
  · intro β j Δ keep noAux
    rw [tripleInputsRename] at noAux
    have held := renameInto valid j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at held ⊢
    exact zeroBranchElim sourceIsAux p (constantZero 3) (suc z) _ noAux held
  · intro β j Δ n keep aux
    rw [tripleInputsRename] at aux
    have held := renameInto valid j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at held ⊢
    have impossible := successorBranchElim sourceIsAux p (constantZero 3) (suc z) n _ aux held
    have bad := valueUnique (constantZero 3) (suc z) z _ impossible (constantZeroValue _)
    exact bad.map (fun e => Derivation.explosion (sucNeZeroApply e))

theorem exact_OpenStatFrontMasks : OpenStatFrontMasks := by
  intro S K Decl origin leaf installed B α Γ q payload r held
  let shape := statFrontLeaf origin
  let mark := statMarkFrontLeaf Decl shape
  let rank := statRankFrontLeaf S K mark
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have original : D B Γ (programGraph (branch sourceIsAux (leaf 4) (constantZero 3)) (suc z) xs) := by
    simpa only [bit,leafAtAuxiliary,show (4 : Nat) < 6 by decide,if_true,xs] using held
  have accepted := openAux (leaf 4) q payload r original
  rw [installed] at accepted
  have inner : D B Γ (programGraph (branch sourceIsAux (rank 4) (constantZero 3)) (suc z) xs) := by
    simpa only [rank,mark,shape,xs,leafAtAuxiliary,show (4 : Nat) < 6 by decide,if_true] using accepted
  have actual := openAux (rank 4) q payload r inner
  have rankRow := conjunctionRecover (mark 4) (physicalStatRankMask S K) xs
    (by simpa only [xs,rank,statRankFrontLeaf,if_true,eq_self] using actual)
  have markRow := conjunctionRecover (shape 4) (rawStatMarkCheck Decl) xs
    (by simpa only [mark,statMarkFrontLeaf,if_true,eq_self] using andL rankRow)
  have shapeRow := conjunctionRecover (origin 4) (conjunction rawStatShapeCheck rawStatBagsCheck) xs
    (by simpa only [shape,statFrontLeaf,if_true,eq_self] using andL markRow)
  have reports := conjunctionRecover rawStatShapeCheck rawStatBagsCheck xs (andR shapeRow)
  exact ⟨andL reports,andR reports,andR markRow,andR rankRow⟩

#print axioms exact_OpenStatFrontMasks

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontMasksProofV1
