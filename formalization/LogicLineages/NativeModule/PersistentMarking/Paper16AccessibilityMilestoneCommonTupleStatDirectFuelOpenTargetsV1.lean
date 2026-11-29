module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1

/-! Exact original statDirectFuel AST; no larger fuel or replacement checker. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (statDirectFuel)

def OpenStatDirectFuelReport : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (cap ctx ty path keys rows : OTerm α),
    D B Γ (unary statPathFuel path cap) →
    D B Γ (programGraph statRepeat keys ![cap,addressCapTerm cap ctx ty]) →
    D B Γ (programGraph statRepeat rows ![cap,insertionCapTerm cap ctx ty path]) →
    D B Γ (programGraph statDirectFuel (suc (directCapTerm keys rows)) ![cap,ctx,ty])
def OpenStatDirectCertificateWithinFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (cap ctx ty path keys rows fuel kept removed inserted : OTerm α),
    D B Γ (unary statPathFuel path cap) →
    D B Γ (programGraph statRepeat keys ![cap,addressCapTerm cap ctx ty]) →
    D B Γ (programGraph statRepeat rows ![cap,insertionCapTerm cap ctx ty path]) →
    D B Γ (programGraph statDirectFuel fuel ![cap,ctx,ty]) →
    D B Γ (ltF kept (suc keys)) → D B Γ (ltF removed (suc keys)) → D B Γ (ltF inserted (suc rows)) →
    D B Γ (ltF (tripleTerm 5 kept removed inserted) fuel)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenTargetsV1
