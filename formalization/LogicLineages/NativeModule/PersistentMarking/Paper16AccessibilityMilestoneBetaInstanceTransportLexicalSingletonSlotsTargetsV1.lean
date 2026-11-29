module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSlotReflectTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPrefixSlotTargetsV1 (lexicalSlotAt)

def OpenLexicalSingletonOlderSlot : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (depth gap index src dst sourceTail destTail dom ty : OTerm α),
    D B Γ (eqn (OrdinaryArithmetic.addTerm depth (suc gap)) index) →
    D B Γ (programGraph dropContext sourceTail ![depth,src]) →
    D B Γ (programGraph dropContext destTail ![depth,dst]) →
    D B Γ (eqn sourceTail (rawCons dom destTail)) →
    D B Γ (lexicalSlotAt index src ty) →
    D B Γ (lexicalSlotAt (OrdinaryArithmetic.addTerm depth gap) dst ty)

def OpenLexicalSingletonHitType : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (depth index src sourceTail destTail dom ty : OTerm α),
    D B Γ (eqn index depth) →
    D B Γ (programGraph dropContext sourceTail ![depth,src]) →
    D B Γ (eqn sourceTail (rawCons dom destTail)) →
    D B Γ (lexicalSlotAt index src ty) →
    D B Γ (eqn dom ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonSlotsTargetsV1
