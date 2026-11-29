module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOriginChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue compositionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_LiteralSingletonMember)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph appears)
open NumberedWindowInternalScratchAppendOriginChecks (exact_OpenScratchAppendOrigin)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1 (exact_OpenCopyGuardMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem verifiedUnion (target old fresh child single union : OTerm α)
    (gate : Nonempty (Derivation B Γ (programGraph fAbsExtraCover (suc z) ![target,old,fresh])))
    (member : Nonempty (Derivation B Γ (memberGraph target child)))
    (one : Nonempty (Derivation B Γ (consGraph single fresh z)))
    (joined : Nonempty (Derivation B Γ (appendGraph union old single))) :
    Nonempty (Derivation B Γ (memberGraph old child ⊔ eqn fresh child)) := by
  let xs : Fin 3 → OTerm α := ![target,old,fresh]
  let makeOne : Fin 2 → Program 3 := ![.projection 2,constantZero 3]
  have singleValue : Nonempty (Derivation B Γ (programGraph (.composition consCode makeOne) single xs)) := by
    apply compositionValue consCode makeOne single xs ![fresh,z] one
    intro i
    exact Fin.cases (projectionValue 2 xs)
      (Fin.cases (constantZeroValue xs) (fun j => Fin.elim0 j)) i
  let makeUnion : Fin 2 → Program 3 := ![.projection 1,.composition consCode makeOne]
  have unionValue : Nonempty (Derivation B Γ (programGraph appendFresh union xs)) := by
    apply compositionValue append makeUnion union xs ![old,single] joined
    intro i
    exact Fin.cases (projectionValue 1 xs) (Fin.cases singleValue (fun j => Fin.elim0 j)) i
  have accepted : Nonempty (Derivation B Γ
      (programGraph (allCopyRelations memberOfUnion) (suc z) ![target,union])) := by
    apply compositionRecover (allCopyRelations memberOfUnion) ![.projection 0,appendFresh]
      (suc z) xs ![target,union] gate
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases unionValue (fun j => Fin.elim0 j)) i
  have inside := exact_OpenCopyGuardMember memberOfUnion B α Γ target union child accepted member
  let tape : Fin 2 → OTerm α := ![child,union]
  have memberUnion : Nonempty (Derivation B Γ (memberGraph union child)) := by
    apply compositionRecover scratchMember ![.projection 1,.projection 0] (suc z) tape ![union,child] inside
    intro i
    exact Fin.cases (projectionValue 1 tape) (Fin.cases (projectionValue 0 tape) (fun j => Fin.elim0 j)) i
  have sides := exact_OpenScratchAppendOrigin B α Γ old single union child joined memberUnion
  change Nonempty (Derivation B Γ (memberGraph old child ⊔ memberGraph single child)) at sides
  apply stationaryCases sides
  · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
  · have memberSingle : Nonempty (Derivation B (memberGraph single child :: Γ) (memberGraph single child)) := hyp
    obtain ⟨same⟩ := exact_LiteralSingletonMember B α (memberGraph single child :: Γ)
      single fresh child (wk one) memberSingle
    exact ⟨orRight same⟩

theorem exact_FAbsExtraOrigin : FAbsExtraOrigin := by
  intro B α Γ target old fresh child gate member
  apply programCases consCode ![fresh,z] (memberGraph old child ⊔ eqn fresh child)
  intro β j Δ single keep one
  simp only [binaryInputsRename,zRelabel] at one
  let T := target.relabel j
  let X := old.relabel j
  let F := fresh.relabel j
  let A := child.relabel j
  change Nonempty (Derivation B Δ ((memberGraph old child).relabel j ⊔ (eqn fresh child).relabel j))
  rw [graphRename,eqnRelabel]
  have gate' := renameInto gate j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at gate'
  have member' := renameInto member j Δ keep
  rw [graphRename] at member'
  apply programCases append ![X,single] (memberGraph X A ⊔ eqn F A)
  intro γ k Θ union retain joined
  rw [binaryInputsRename] at joined
  change Nonempty (Derivation B Θ ((memberGraph X A).relabel k ⊔ (eqn F A).relabel k))
  rw [graphRename,eqnRelabel]
  have gate'' := renameInto gate' k Θ retain
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at gate''
  have member'' := renameInto member' k Θ retain
  rw [graphRename] at member''
  have singleStill := renameInto one k Θ retain
  simp only [programRename,binaryInputsRename,zRelabel] at singleStill
  exact verifiedUnion (T.relabel k) (X.relabel k) (F.relabel k) (A.relabel k)
    (single.relabel k) union gate'' member'' singleStill joined

#print axioms exact_FAbsExtraOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraProofV1
