module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Object count growth in the literal original Stat sparse cons scan. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalAdditionLawsProof (add)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)

def OpenStatRepeatStrictStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n head out next : OTerm α),
    D B Γ (programGraph statRepeat out ![n,head]) →
    D B Γ (programGraph statRepeat next ![suc n,head]) → D B Γ (ltF out next)

def OpenStatRepeatAddWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (extra n head out bound : OTerm α),
    D B Γ (programGraph statRepeat out ![n,head]) →
    D B Γ (programGraph statRepeat bound ![add n extra,head]) → D B Γ (ltF out (suc bound))

def OpenStatRepeatCountWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n m head out bound : OTerm α),
    D B Γ (ltF n (suc m)) → D B Γ (programGraph statRepeat out ![n,head]) →
    D B Γ (programGraph statRepeat bound ![m,head]) → D B Γ (ltF out (suc bound))

def OpenStatRepeatBothWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n m h H out bound : OTerm α),
    D B Γ (ltF n (suc m)) → D B Γ (ltF h (suc H)) →
    D B Γ (programGraph statRepeat out ![n,h]) → D B Γ (programGraph statRepeat bound ![m,H]) →
    D B Γ (ltF out (suc bound))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
