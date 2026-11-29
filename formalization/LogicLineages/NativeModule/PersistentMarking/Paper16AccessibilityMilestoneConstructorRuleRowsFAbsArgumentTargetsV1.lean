module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareValues)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1 (fAbsExtraCover)

def fAbsBaseCheck (i : Program 1) (L : Program 3) (types : List Nat) : Program 3 :=
  .composition (compareValues equalityTest (scratchBag i L types false)) ![.projection 0,.projection 1]

def fAbsExtrasCheck (i : Program 1) (L : Program 3) (types : List Nat) : Program 3 :=
  let p := scratchBag i L types true
  .composition fAbsExtraCover ![
    .composition p (fun _ => .projection 0),
    .composition p (fun _ => .projection 1),
    .projection 2]

def fAbsArgumentsCheck (i : Program 1) (L : Program 3) (types : List Nat) : Program 3 :=
  conjunction (fAbsBaseCheck i L types) (fAbsExtrasCheck i L types)

def FAbsArgumentOrigin : Prop :=
  ∀ (i : Program 1) (L : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (target x fresh a : OTerm α),
    Nonempty (Derivation B Γ (programGraph (fAbsArgumentsCheck i L types) (suc z) ![target,x,fresh])) →
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![target,a])) →
    Nonempty (Derivation B Γ
      (programGraph (constructorArgument i L types) (suc z) ![x,a] ⊔ eqn fresh a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
