module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundCarrierTargetsV2

/-! The bound source's actual slot follows from the selected joined window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)

def CoherentJoinedBoundSlot : Prop :=
  ∀ (s : Settings) (inner lexical : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty idx out : OTerm α),
    let Tg := selectedBiAuxType s T TV
    let base := coherentBase (finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))) lexical
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    Nonempty (Derivation B Γ (windowAt Q ctx out (namedTerm 1 ty idx))) →
    Nonempty (Derivation B Γ (programGraph slotCheck (suc z) ![idx,ctx,ty])) ∧
    Nonempty (Derivation B Γ (eqn out ty))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotTargetsV1
