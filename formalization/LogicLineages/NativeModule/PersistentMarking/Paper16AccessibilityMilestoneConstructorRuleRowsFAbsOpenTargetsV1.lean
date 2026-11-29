module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1

def fAbsLambdaTerm {α : Type} (f dom cod label base extras : OTerm α) : OTerm α :=
  rawCons (numeral 2) (packedBody [dom,rawCons (numeral 5) (packedBody [f,cod,label,base,extras])])

structure FAbsLiteralReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (q w r f dom cod label base extras : OTerm α) : Prop where
  sourceShape : D B Γ (bit (onRaw (nodeGood (literal 1 5) 5) 0) ![q,w,r])
  arrowShape : D B Γ (bit (.composition cellGood ![frameSlot 1 0]) ![q,w,r])
  positiveLabel : D B Γ (bit (nonzeroBit (frameSlot 2 0)) ![q,w,r])
  parsedExtras : D B Γ (bit (nonzeroBit fAbsParsedExtras) ![q,w,r])
  head : D B Γ (programGraph (frameSlot 0 0) f ![q,w,r])
  domain : D B Γ (programGraph fAbsDomain dom ![q,w,r])
  codomain : D B Γ (programGraph fAbsCodomain cod ![q,w,r])
  lowerLabel : D B Γ (programGraph fAbsLabel label ![q,w,r])
  shiftedBase : D B Γ (programGraph fAbsBase base ![q,w,r])
  appendedExtras : D B Γ (programGraph fAbsExtras extras ![q,w,r])
  lambda : D B Γ (eqn r (fAbsLambdaTerm f dom cod label base extras))

/-- Positive original FAbs leaf reports give the literal target lambda
and all actual output components at the same original open raw tape. -/
def FAbsOpenLeaf : Prop :=
  ∀ (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r : OTerm α) (goal : Formula α),
    D B Γ (bit (fAbsFrontLeaf leaves 5) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f d c l bs es : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (bit (leaves 5) ![q.relabel j,w.relabel j,r.relabel j]) →
      FAbsLiteralReports B Δ (q.relabel j) (w.relabel j) (r.relabel j) f d c l bs es →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1
