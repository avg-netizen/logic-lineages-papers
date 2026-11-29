module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1

/-! Newest and older bound reports on the actual same addressed stack. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackGuard stackInstance)

def FramedNewestBound : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy boundTy u b w source destination bare uRaw wContext wType wRaw : OTerm α),
    let src := rawCons entryTy source
    let stack := frameTerm src destination (rawCons (rawCons entryTy u) bare)
    let core := frameInstanceCore least (cursorSeed seed)
    G B Γ slotCheck (suc z) ![z,src,boundTy] →
    Nonempty (Derivation B Γ (addressReport b src boundTy (boundTerm boundTy z))) →
    Nonempty (Derivation B Γ (addressReport u destination entryTy uRaw)) →
    Nonempty (Derivation B Γ (addressReport w wContext wType wRaw)) →
    G B Γ least (suc uRaw) ![destination,entryTy,uRaw] →
    G B Γ (stackInstance scalar core) (suc z) ![stack,b,w] →
    Nonempty (Derivation B Γ (eqn entryTy boundTy)) ∧
    Nonempty (Derivation B Γ (eqn w u))

def FramedOlderBoundCore : Prop :=
  ∀ (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entryTy ty u b predecessor w source destination bare idx wContext wType wRaw selected : OTerm α),
    let old := frameTerm source destination bare
    let pushedBare := rawCons (rawCons entryTy u) bare
    let src := rawCons entryTy source
    let stack := frameTerm src destination pushedBare
    let core := frameInstanceCore least (cursorSeed seed)
    Nonempty (Derivation B Γ (addressReport b src ty (boundTerm ty (suc idx)))) →
    Nonempty (Derivation B Γ (addressReport predecessor source ty (boundTerm ty idx))) →
    Nonempty (Derivation B Γ (addressReport w wContext wType wRaw)) →
    G B Γ (cursorSeed seed) selected ![pushedBare,boundTerm ty (suc idx)] →
    (G B Γ core (suc z) ![stack,b,w] ↔ G B Γ core (suc z) ![old,predecessor,w])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundTargetsV1
