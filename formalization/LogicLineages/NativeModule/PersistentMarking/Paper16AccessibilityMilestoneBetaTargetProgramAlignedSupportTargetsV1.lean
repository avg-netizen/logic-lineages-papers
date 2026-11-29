module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaOperandAlignmentProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectPhysicalReportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (someHopCalls)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)

def AddressReportRetape : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y sc st after ctx ty selected : OTerm α),
    D B Γ (addressReport y sc st after) →
    D B Γ (eqn sc ctx) →
    D B Γ (eqn st ty) →
    D B Γ (eqn after selected) →
    D B Γ (addressReport y ctx ty selected)

/-- A physical hop accepted by the installed guarded raw checker pays
the exact scalar predicate at its reported destination address. -/
def ScalarFromReportedHop : Prop :=
  ∀ (i cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y sc st before after cert : OTerm α),
    D B Γ (addressReport y sc st after) →
    D B Γ (unary cv (suc z) sc) →
    D B Γ (unary tv (suc z) st) →
    D B Γ (someHopCalls (rawWithTarget i cv tv raw L) L sc st before cert after) →
    D B Γ (unary i (suc z) y)

def AlignedBetaRowRename : Prop :=
  ∀ (L₀ L : Program 3) (U : Program 2) (B : Positive (Fin 1)) (α β : Type)
    (Γ : List (Formula α)) (Δ : List (Formula β)) (j : α → β),
    (∀ p ∈ Γ, p.relabel j ∈ Δ) →
    ∀ (ctx dom cod fn arg sc st after q r d e f a bind body y : OTerm α),
    AlignedBetaRow L₀ L U B Γ ctx dom cod fn arg sc st after q r d e f a bind body y →
    AlignedBetaRow L₀ L U B Δ
      (ctx.relabel j) (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j)
      (sc.relabel j) (st.relabel j) (after.relabel j) (q.relabel j) (r.relabel j)
      (d.relabel j) (e.relabel j) (f.relabel j) (a.relabel j) (bind.relabel j) (body.relabel j)
      (y.relabel j)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportTargetsV1

