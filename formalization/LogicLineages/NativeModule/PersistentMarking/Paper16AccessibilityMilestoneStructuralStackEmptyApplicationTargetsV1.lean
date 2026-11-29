module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendTargets

/-! The original application under the literal identity environment. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackEmptyApplicationTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)

def StackInstanceAtZero : Prop :=
  ∀ (scalar : Program 1) (core : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    Nonempty (Derivation B Γ (eqn e z)) →
    (G B Γ (stackInstance scalar core) (suc z) ![e,q,r] ↔
      Nonempty (Derivation B Γ (eqn q r)))

def EmptyFrameApplication : Prop :=
  ∀ (scalar : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (e x u q r : OTerm α),
    let I := stackInstance scalar (admittedFrameCore scalar least seed)
    let app := applicationGuard scalar least
    Nonempty (Derivation B Γ (eqn e z)) →
    G B Γ I (suc z) ![e,q,r] →
    G B Γ app (suc z) ![x,u,q] →
    G B Γ I (suc z) ![e,x,x] ∧ G B Γ I (suc z) ![e,u,u] ∧
      G B Γ app (suc z) ![x,u,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackEmptyApplicationTargetsV1
