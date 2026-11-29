module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets

/-! Keep the two original lexical drop calls next to the matched binder prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1 (dropFramePair)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (matrixContextAt OpenLexicalMatrixContextPush)

def matchedDropGuard (R : Program 2) : Program 4 := .composition R ![.projection 0,dropFramePair]

def matchedDropContext (R : Program 2) : Program 4 :=
  conjunction (prefixContext R) (matchedDropGuard R)

def MatchedDropReports : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth src dst rawSrc rawDst : OTerm α),
    G B Γ dropContext rawSrc ![depth,src] →
    G B Γ dropContext rawDst ![depth,dst] →
    (G B Γ (matchedDropGuard R) (suc z) ![entries,depth,src,dst] ↔
      G B Γ R (suc z) ![entries,rawCons rawSrc rawDst])

def MatchedDropCases : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries depth src dst : OTerm α) (goal : Formula α),
    G B Γ (matchedDropGuard R) (suc z) ![entries,depth,src,dst] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rawSrc rawDst : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ dropContext rawSrc ![depth.relabel j,src.relabel j] →
      G B Δ dropContext rawDst ![depth.relabel j,dst.relabel j] →
      G B Δ R (suc z) ![entries.relabel j,rawCons rawSrc rawDst] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def MatchedDropContextInit : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (entries src dst : OTerm α),
    G B Γ R (suc z) ![entries,rawCons src dst] →
    Nonempty (Derivation B Γ (matrixContextAt (matchedDropContext R) entries z src dst))

def MatchedDropContextPush : Prop := ∀ R, OpenLexicalMatrixContextPush (matchedDropContext R)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1
