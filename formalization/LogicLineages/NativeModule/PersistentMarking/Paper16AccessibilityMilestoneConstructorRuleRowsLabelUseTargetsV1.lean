module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

/-! Use the two literal root reports to open the canonical guard and
supply the exact selected lexicographic comparison conclusion. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareConstructors)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

def RawRootAtFromReports : Prop :=
  ∀ (tag arity : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload : OTerm α),
    Nonempty (Derivation B Γ (bit rootTest ![q,w,r])) →
    Nonempty (Derivation B Γ (programGraph (frameSlot 0 1) payload ![q,w,r])) →
    Nonempty (Derivation B Γ (bit (guard tag arity) ![q,payload,r])) →
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) (suc z) ![ctx,ty,q,w,r]))

def EarlierFromLabelGate : Prop :=
  ∀ (Q : ConstructorPrograms) (direct : Program 3) (bf ef : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y x : OTerm α),
    Nonempty (Derivation B Γ (Accepted (expectedLabelEarlier Q) y x)) →
    Nonempty (Derivation B Γ (Accepted (compareConstructors direct Q bf ef) y x))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1
