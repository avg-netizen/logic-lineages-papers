module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

/-! Exact root/step AST of the original wrappedWitnessProgram, with its
count and cap retained separately for original object comparisons. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalAdditionLawsProof (add)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)

def wrappedFuelBase : Program 1 :=
  let zero := constantZero 1
  let mark := consOf zero (consOf .succ zero)
  consOf zero (consOf mark zero)
def wrappedFuelStep : Program 3 :=
  consOf (literal 3 1) (consOf (.projection 1) (constantZero 3))
def wrappedFuelLoop : Program 2 := .recursion wrappedFuelBase wrappedFuelStep

def OpenStatWrappedFuelZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cap : OTerm α),
    D B Γ (programGraph wrappedFuelLoop (rootWitnessTerm (markPayload (suc cap))) ![z,cap])
def OpenStatWrappedFuelStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n cap prior : OTerm α),
    D B Γ (programGraph wrappedFuelLoop prior ![n,cap]) →
    D B Γ (programGraph wrappedFuelLoop (lambdaWitnessTerm prior) ![suc n,cap])
def OpenStatWrappedFuelHeadWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n h H out bound : OTerm α),
    D B Γ (ltF h (suc H)) → D B Γ (programGraph wrappedFuelLoop out ![n,h]) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,H]) → D B Γ (ltF out (suc bound))
def OpenStatWrappedFuelStrictStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n cap out next : OTerm α),
    D B Γ (programGraph wrappedFuelLoop out ![n,cap]) →
    D B Γ (programGraph wrappedFuelLoop next ![suc n,cap]) → D B Γ (ltF out next)
def OpenStatWrappedFuelAddWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (extra n cap out bound : OTerm α),
    D B Γ (programGraph wrappedFuelLoop out ![n,cap]) →
    D B Γ (programGraph wrappedFuelLoop bound ![add n extra,cap]) → D B Γ (ltF out (suc bound))
def OpenStatWrappedFuelCountWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n m cap out bound : OTerm α),
    D B Γ (ltF n (suc m)) → D B Γ (programGraph wrappedFuelLoop out ![n,cap]) →
    D B Γ (programGraph wrappedFuelLoop bound ![m,cap]) → D B Γ (ltF out (suc bound))
def OpenStatWrappedFuelBothWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n m h H out bound : OTerm α),
    D B Γ (ltF n (suc m)) → D B Γ (ltF h (suc H)) →
    D B Γ (programGraph wrappedFuelLoop out ![n,h]) → D B Γ (programGraph wrappedFuelLoop bound ![m,H]) →
    D B Γ (ltF out (suc bound))
def OpenActualWrappedWitnessFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cap out : OTerm α),
    D B Γ (programGraph wrappedFuelLoop out ![cap,cap]) → D B Γ (unary wrappedWitnessProgram out cap)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
