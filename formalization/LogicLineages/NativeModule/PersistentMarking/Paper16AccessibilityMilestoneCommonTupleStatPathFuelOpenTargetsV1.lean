module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1

/-! Original executable statPathFuel on arbitrary object caps. A constructed
bounded path is compared with this exact original output, not a larger fuel. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary hopCodeTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)

def OpenStatPathFuelReport : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cap witness bound : OTerm α),
    D B Γ (unary wrappedWitnessProgram witness cap) →
    D B Γ (programGraph statRepeat bound ![suc cap,hopCodeTerm cap cap witness cap]) →
    D B Γ (unary statPathFuel (suc bound) cap)
def OpenStatPathWithinOriginalFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (cap witness fuel count hop bound certificate : OTerm α),
    D B Γ (unary wrappedWitnessProgram witness cap) → D B Γ (unary statPathFuel fuel cap) →
    D B Γ (ltF count (suc (suc cap))) →
    D B Γ (ltF hop (suc (hopCodeTerm cap cap witness cap))) →
    D B Γ (programGraph statRepeat bound ![count,hop]) →
    D B Γ (ltF certificate (suc bound)) → D B Γ (ltF certificate fuel)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenTargetsV1
