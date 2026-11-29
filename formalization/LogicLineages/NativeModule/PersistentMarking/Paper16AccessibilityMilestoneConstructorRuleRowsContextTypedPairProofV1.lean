module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 `f13b7e809ef1c4e8aac7a50d6582420d1ad8c1f3ad85478aa53dbd394f0ff4f5`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenProofV1 (exact_OpenCheckedPairMembers)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusErase exact_OpenTypedFocusPair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenTypedPairedErase (Ann : Program 1) (slot : Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q w r n : OTerm α)
    (held : D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (suc n) ![q,w,r])) :
    D B Γ (programGraph (pairedWith focusChecked slot) (suc n) ![q,w,r]) := by
  let reads := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  apply programCompositionCases (typedFocus Ann) reads (suc n) ![q,w,r] _ held
  intro β j ys Δ keep report values
  simp only [programRename,tripleInputsRename,sucRelabel]
  simp only [sucRelabel] at report
  exact compositionValue focusChecked reads (suc (n.relabel j)) ![q.relabel j,w.relabel j,r.relabel j] ys
    (exact_OpenTypedFocusErase Ann B β Δ ys (n.relabel j) report)
    (by intro i; simpa only [tripleInputsRename] using values i)

theorem exact_OpenTypedPairedMembership : OpenTypedPairedMembership := by
  intro Ann slot B α Γ q w r index qs rs left right a b τa τb readIndex readSrc readDst
    parseSrc parseDst typeA typeB checked
  let reads := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let ys : Fin 3 → OTerm α := ![index,qs,rs]
  have columns (i : Fin 3) : D B Γ (programGraph (reads i) (ys i) xs) :=
    Fin.cases readIndex (Fin.cases readSrc (Fin.cases readDst (fun j => Fin.elim0 j))) i
  have focus := compositionRecover (typedFocus Ann) reads (rawCons a b) xs ys checked columns
  obtain ⟨old,equal⟩ := (exact_OpenTypedFocusPair Ann B α Γ ys a b τa τb typeA typeB).mp focus
  have pair : D B Γ (programGraph (pairedWith focusChecked slot) (rawCons a b) xs) :=
    compositionValue focusChecked reads (rawCons a b) xs ys old columns
  exact ⟨pair,equal,exact_OpenCheckedPairMembers slot B α Γ q w r index qs rs left right a b
    readIndex readSrc readDst parseSrc parseDst pair⟩

#print axioms exact_OpenTypedPairedErase
#print axioms exact_OpenTypedPairedMembership
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairProofV1
