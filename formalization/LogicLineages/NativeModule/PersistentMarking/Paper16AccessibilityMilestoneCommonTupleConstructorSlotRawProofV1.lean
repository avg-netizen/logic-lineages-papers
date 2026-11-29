module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Actual structural raw constructor lifting for a single varying slot.
Frozen overall target877f41047267cb313816e0224dac790fb1604e7b3dd48b62e027e0edc68c2ec1. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotRawProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextProofV1 (exact_OpenExchangeSparsePrepend)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1 (exchangeTermAlternatives)
open Paper16AccessibilityMilestoneStructuralStackExchangeListPartsProofV1 (exact_OpenExchangeConsParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_ConstructorSlotRaw (H : Program 2) (Decl : Program 1) (Bag : Program 2)
    (numbered extras : Bool) (head ty stamp fixed front tail left right args args' : OTerm α)
    (child : G B Γ (exchangeProjection true H Decl Bag) (suc z) ![left,right])
    (first : G B Γ sparsePrepend args ![front,rawCons left tail])
    (second : G B Γ sparsePrepend args' ![front,rawCons right tail]) :
    G B Γ (exchangeProjection true H Decl Bag) (suc z)
      ![slotParent numbered extras head ty stamp fixed args,slotParent numbered extras head ty stamp fixed args'] := by
  have atHead := (exact_OpenExchangeConsParts H Decl Bag B α Γ left right tail tail).mpr
    ⟨orLeft (Derivation.conjunctionIntroduction (Classical.choice child) (refl tail))⟩
  have whole := exact_OpenExchangeSparsePrepend H Decl Bag B α Γ front
    (rawCons left tail) (rawCons right tail) args args' atHead first second
  cases numbered
  · have parts : D B Γ (exchangeTermAlternatives H Decl Bag 4 [head,args] [head,args']) :=
      ⟨orRight (Derivation.conjunctionIntroduction (refl head) (Classical.choice whole))⟩
    exact (exact_OpenExchangeTermParts H Decl Bag 4 2 B α Γ [head,args] [head,args'] (by simp) rfl rfl).mpr parts
  · cases extras
    · have lists : D B Γ ((programGraph (exchangeProjection false H Decl Bag) (suc z) ![args,args'] ⊓ eqn fixed fixed) ⊔
          (eqn args args' ⊓ programGraph (exchangeProjection false H Decl Bag) (suc z) ![fixed,fixed])) :=
        ⟨orLeft (Derivation.conjunctionIntroduction (Classical.choice whole) (refl fixed))⟩
      have parts : D B Γ (exchangeTermAlternatives H Decl Bag 5
          [head,ty,stamp,args,fixed] [head,ty,stamp,args',fixed]) :=
        andI ⟨refl ty⟩ (andI ⟨refl stamp⟩
          ⟨orRight (Derivation.conjunctionIntroduction (refl head) (Classical.choice lists))⟩)
      exact (exact_OpenExchangeTermParts H Decl Bag 5 5 B α Γ
        [head,ty,stamp,args,fixed] [head,ty,stamp,args',fixed] (by simp) rfl rfl).mpr parts
    · have lists : D B Γ ((programGraph (exchangeProjection false H Decl Bag) (suc z) ![fixed,fixed] ⊓ eqn args args') ⊔
          (eqn fixed fixed ⊓ programGraph (exchangeProjection false H Decl Bag) (suc z) ![args,args'])) :=
        ⟨orRight (Derivation.conjunctionIntroduction (refl fixed) (Classical.choice whole))⟩
      have parts : D B Γ (exchangeTermAlternatives H Decl Bag 5
          [head,ty,stamp,fixed,args] [head,ty,stamp,fixed,args']) :=
        andI ⟨refl ty⟩ (andI ⟨refl stamp⟩
          ⟨orRight (Derivation.conjunctionIntroduction (refl head) (Classical.choice lists))⟩)
      exact (exact_OpenExchangeTermParts H Decl Bag 5 5 B α Γ
        [head,ty,stamp,fixed,args] [head,ty,stamp,fixed,args'] (by simp) rfl rfl).mpr parts

#print axioms exact_ConstructorSlotRaw
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotRawProofV1
