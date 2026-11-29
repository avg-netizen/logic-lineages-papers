module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)

/-- The original accepted FAbs row and an arbitrary syntax-accepted
argument produce the actual installed beta contraction. Its raw
numbered image retains the original head, original base, and exact
extra append at the predecessor label. -/
def FAbsLiteralBeta : Prop :=
  ∀ (V : Program 1) (H : Program 2) (leaves : Nat → Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f dom cod label base extras w r arg : OTerm α) (goal : Formula α),
    let q := numberedTerm f (rawCons dom cod) (suc label) base extras
    D B Γ (zeroShiftRaw q) → D B Γ (unary V (suc z) arg) →
    D B Γ (bit (fAbsClosedFrontLeaf V leaves 5) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (shiftBase lambdaExtras old inserted joined extraRaw : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (r.relabel j) (fAbsLambdaTerm (f.relabel j) (dom.relabel j) (cod.relabel j)
        (label.relabel j) shiftBase lambdaExtras)) →
      D B Δ (parserGraph (suc old) (extras.relabel j)) →
      D B Δ (consGraph inserted (arg.relabel j) z) →
      D B Δ (appendGraph joined old inserted) → D B Δ (parserGraph (suc joined) extraRaw) →
      D B Δ (programGraph (matrixBetaAt V H)
        (suc (numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) (base.relabel j) extraRaw))
        ![arg.relabel j,numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) shiftBase lambdaExtras]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaTargetsV1
