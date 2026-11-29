module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectWitnessEnvelopeTargets

/-! Exact sparse field caps of the original direct certificate fuel.
The context is physical; type/raw/path caps remain explicit premises. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def addressCapTerm {α : Type} (cap ctx ty : OTerm α) : OTerm α := addressTerm ctx ty cap
def insertionCapTerm {α : Type} (cap ctx ty path : OTerm α) : OTerm α :=
  tripleTerm 4 (addressCapTerm cap ctx ty) (addressCapTerm cap ctx ty) path
def directCapTerm {α : Type} (keys rows : OTerm α) : OTerm α := tripleTerm 5 keys keys rows

def OpenStatAddressCapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw cap typeCap : OTerm α),
    D B Γ (ltF ty (suc typeCap)) → D B Γ (ltF raw (suc cap)) →
    D B Γ (ltF (addressTerm ctx ty raw) (suc (addressCapTerm cap ctx typeCap)))
def OpenStatInsertedCapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx cap typeCap path target owner cert : OTerm α),
    D B Γ (ltF target (suc (addressCapTerm cap ctx typeCap))) →
    D B Γ (ltF owner (suc (addressCapTerm cap ctx typeCap))) → D B Γ (ltF cert (suc path)) →
    D B Γ (ltF (tripleTerm 4 target owner cert) (suc (insertionCapTerm cap ctx typeCap path)))
def OpenStatDirectCapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (kept removed inserted keys rows : OTerm α),
    D B Γ (ltF kept (suc keys)) → D B Γ (ltF removed (suc keys)) → D B Γ (ltF inserted (suc rows)) →
    D B Γ (ltF (tripleTerm 5 kept removed inserted) (suc (directCapTerm keys rows)))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
