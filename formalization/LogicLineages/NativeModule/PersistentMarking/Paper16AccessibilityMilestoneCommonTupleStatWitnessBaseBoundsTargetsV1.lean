module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1

/-! Original literal Mark and Lower certificates fit the actual wrapper base.
Lower uses a proper sparse field bound; no numeric reflection is required. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)

def OpenRootWitnessWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D B Γ (ltF a (suc b)) → D B Γ (ltF (rootWitnessTerm a) (suc (rootWitnessTerm b)))
def OpenMarkWitnessWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D B Γ (ltF a (suc b)) →
    D B Γ (ltF (rootWitnessTerm (markPayload a)) (suc (rootWitnessTerm (markPayload b))))
def OpenLowerWitnessFuelBase : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cap : OTerm α),
    D B Γ (ltF (rootWitnessTerm lowerPayload) (suc (rootWitnessTerm (markPayload (suc cap)))))
def OpenMarkWitnessFuelBase : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (stamp cap : OTerm α),
    D B Γ (ltF stamp (suc (suc cap))) →
    D B Γ (ltF (rootWitnessTerm (markPayload stamp)) (suc (rootWitnessTerm (markPayload (suc cap)))))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsTargetsV1
