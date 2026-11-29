module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1

/-! Read the original FAbs source stamp, physical fields and exact
sparse parse/append witnesses from the accepted original leaf. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf fAbsSourceExtras)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
  (nonzeroBit fAbsLabel fAbsDomain fAbsShiftedExtras fAbsExtras fAbsParsedExtras)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (FAbsLiteralReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)

def OpenFAbsPositiveSourceStamp : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r label : OTerm α)
    (goal : Formula α),
    D B Γ (bit (nonzeroBit (frameSlot 2 0)) ![q,w,r]) →
    D B Γ (programGraph fAbsLabel label ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph (frameSlot 2 0) (suc (label.relabel j)) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenFAbsSourceCoordinates : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r f dom cod label lifted full old : OTerm α) (goal : Formula α),
    FAbsLiteralReports B Γ q w r f dom cod label lifted full →
    D B Γ (programGraph fAbsSourceExtras (suc old) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (bs es shifted : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput (f.relabel j) (rawCons (dom.relabel j) (cod.relabel j))
        (suc (label.relabel j)) bs es)) →
      D B Δ (programGraph (frameSlot 3 0) bs ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 4 0) es ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph fAbsShiftedExtras shifted ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph fAbsSourceExtras (suc (old.relabel j)) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenFAbsSourceFrame : Prop :=
  ∀ (V : Program 1) (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r : OTerm α) (goal : Formula α),
    D B Γ (bit (fAbsClosedFrontLeaf V leaves 5) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      FAbsPhysicalImage B Δ f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton
        (q.relabel j) (r.relabel j) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
