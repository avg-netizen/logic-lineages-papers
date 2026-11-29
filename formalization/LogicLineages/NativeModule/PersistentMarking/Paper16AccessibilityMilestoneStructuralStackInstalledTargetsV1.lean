module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1

/-! Compose the written stack programs on the selected window and
recover the actual newest argument's context on a pushed stack. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackInstalledTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth DepthRows)
open Paper16AccessibilityMilestoneStructuralStackAddressTargetsV1
  (stackAddressCore stackContextTest stackTargetContext)
open Paper16AccessibilityMilestoneStructuralStackRawTargetsV1 (stackRawSeed)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2
  (stackPush structuralStack StackBoundaryRows)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def PushedStackTargetContext : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty u e s q r ctx : OTerm α),
    Nonempty (Derivation B Γ (programGraph stackPush (suc z) ![ty,u,e,s])) →
    Nonempty (Derivation B Γ (unary rawContext ctx u)) →
    Nonempty (Derivation B Γ (programGraph stackTargetContext ctx ![s,q,r]))

/-- Actual programs for one window. The head and argument recognizers
are unchanged inputs owned by the constructor phase. -/
def ConcreteInstalledStack : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (head : Program 1) (argument : Program 2),
    ∃ (seed : Program 2) (guard : Program 3) (P : StackPrograms),
      (∀ e q : Nat, evaluate seed (e ::ᵥ q ::ᵥ nil) = stackRawSeed e q) ∧
      (∀ e c d : Nat, evaluate guard (e ::ᵥ c ::ᵥ d ::ᵥ nil) = stackContextTest e c d) ∧
      P = structuralStack A.scalar (stackAddressCore A.least seed guard) head argument ∧
      P.depth = rawDepth ∧
      ∀ c : Nat, DepthRows A c P ∧ StackBoundaryRows A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackInstalledTargetsV1
