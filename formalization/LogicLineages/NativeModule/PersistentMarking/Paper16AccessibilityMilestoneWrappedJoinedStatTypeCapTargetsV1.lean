module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! The actual finite type observer bounds its original type code by the
original Stat type cap, namely the sum of the declared finite codes. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)

def OpenStatTypeCap : Prop :=
  ∀ (K : List Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
    D B Γ (literalMembership (K.map encodeTy) ty) →
    D B Γ (ltF ty (suc (numeral (statTypeCap K))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeCapTargetsV1
