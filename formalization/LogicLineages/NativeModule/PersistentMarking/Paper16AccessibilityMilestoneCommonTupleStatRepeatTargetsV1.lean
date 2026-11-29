module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions

/-! This is literally the sparse cons recursion used by the original
statPathFuel and statDirectFuel, with its object input count retained. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def statRepeat : Program 2 :=
  .recursion (constantZero 1) (consOf (.projection 2) (.projection 1))

def OpenStatRepeatZero : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head : OTerm α),
    D B Γ (programGraph statRepeat z ![z,head])

def OpenStatRepeatStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n head prior : OTerm α),
    D B Γ (programGraph statRepeat prior ![n,head]) →
    D B Γ (programGraph statRepeat (rawCons head prior) ![suc n,head])

def OpenStatRepeatHeadWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n h H out bound : OTerm α),
    D B Γ (ltF h (suc H)) → D B Γ (programGraph statRepeat out ![n,h]) →
    D B Γ (programGraph statRepeat bound ![n,H]) → D B Γ (ltF out (suc bound))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
