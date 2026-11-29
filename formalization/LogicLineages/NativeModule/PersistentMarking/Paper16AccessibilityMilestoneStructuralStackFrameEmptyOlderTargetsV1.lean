module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1

/-! Popping the one-frame environment instantiates the predecessor at empty. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)

def FramedEmptyOlder : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy u dst ty idx b w wContext wType wRaw : OTerm α),
    let src := rawCons entryTy dst
    let bare := rawCons (rawCons entryTy u) z
    let e := frameTerm src dst bare
    let raw := boundTerm ty idx
    let core := frameInstanceCore least (cursorSeed seed)
    Nonempty (Derivation B Γ (addressReport b src ty (boundTerm ty (suc idx)))) →
    Nonempty (Derivation B Γ (addressReport w wContext wType wRaw)) →
    G B Γ least (suc raw) ![dst,ty,raw] →
    G B Γ (stackInstance scalar core) (suc z) ![e,b,w] →
    G B Γ (stackInstance scalar core) (suc z) ![z,addressTerm dst ty raw,w]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEmptyOlderTargetsV1
