module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSlotReflectProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addZero)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackSlotReflectProofV1 (exact_SlotDropReflect)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalSlotNewest exact_LexicalSlotOlder)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1 (exact_OpenLexicalSlotOffset)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1 (lexicalSlotAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalSlotInputRetape (idx earlier src dst ty : OTerm α)
    (indexEq : D B Γ (eqn idx earlier)) (contextEq : D B Γ (eqn src dst))
    (slot : D B Γ (lexicalSlotAt idx src ty)) :
    D B Γ (lexicalSlotAt earlier dst ty) := by
  apply inputsTransport slotCheck (suc z) ![idx,src,ty] ![earlier,dst,ty] _ slot
  intro i
  exact Fin.cases indexEq (Fin.cases contextEq (Fin.cases ⟨refl ty⟩ (fun j => Fin.elim0 j))) i

theorem exact_OpenLexicalSingletonOlderSlot : OpenLexicalSingletonOlderSlot := by
  intro B α Γ depth gap idx src dst sourceTail destTail dom ty compare first last shape slot
  let atSource := OrdinaryArithmetic.addTerm depth (suc gap)
  have payload := exact_LexicalSlotInputRetape idx atSource src src ty (compare.map symm) ⟨refl _⟩ slot
  have relative := exact_SlotDropReflect B α Γ depth (suc gap) src sourceTail ty first payload
  have cell := exact_LexicalSlotInputRetape (suc gap) (suc gap) sourceTail (rawCons dom destTail) ty
    ⟨refl _⟩ shape relative
  have older := (exact_LexicalSlotOlder B α Γ gap dom destTail ty).mp cell
  have whole := exact_OpenLexicalSlotOffset B α Γ gap depth destTail dst ty last older
  exact exact_LexicalSlotInputRetape (OrdinaryArithmetic.addTerm gap depth) (OrdinaryArithmetic.addTerm depth gap)
    dst dst ty ⟨commutativity gap depth⟩ ⟨refl _⟩ whole

theorem exact_OpenLexicalSingletonHitType : OpenLexicalSingletonHitType := by
  intro B α Γ depth idx src sourceTail destTail dom ty equal drop shape slot
  have atDepth := exact_LexicalSlotInputRetape idx (OrdinaryArithmetic.addTerm depth z) src src ty
    (equal.map (fun e => trans e (symm (addZero depth)))) ⟨refl _⟩ slot
  have first := exact_SlotDropReflect B α Γ depth z src sourceTail ty drop atDepth
  have stored := exact_LexicalSlotInputRetape z z sourceTail (rawCons dom destTail) ty ⟨refl _⟩ shape first
  exact (exact_LexicalSlotNewest B α Γ dom destTail ty).mp stored

#print axioms exact_LexicalSlotInputRetape
#print axioms exact_OpenLexicalSingletonOlderSlot
#print axioms exact_OpenLexicalSingletonHitType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsProofV1
