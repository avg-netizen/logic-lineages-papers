module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl GorbowVerifierNormalization List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowInternalCoverCartesianFoldTargets (flatMap)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def failedCopy : Program 2 := .composition consCode ![constantZero 2,constantZero 2]

def failedCopyAt (p : Program 2) : Program 2 := branch (normalize p) failedCopy (constantZero 2)

/-- An actual ordered scratch fold over the target copies. Each rejected
copy emits a failure cell. The outer test accepts precisely an empty fold. -/
def allCopyRelations (p : Program 2) : Program 2 :=
  .composition zeroTest (fun _ : Fin 1 => flatMap (failedCopyAt p))

def OpenCopyGuardMember : Prop :=
  ∀ (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (bag source child : OTerm α),
    Nonempty (Derivation B Γ (programGraph (allCopyRelations p) (suc z) ![bag,source])) →
    Nonempty (Derivation B Γ (memberGraph bag child)) →
    Nonempty (Derivation B Γ (programGraph p (suc z) ![child,source]))

def NumericCopyGuard : Prop :=
  ∀ (p : Program 2) (copies : List Nat) (source : Nat),
    evaluate (allCopyRelations p) (numbersNumber copies ::ᵥ source ::ᵥ nil) =
      (copies.all (fun child => evaluate p (child ::ᵥ source ::ᵥ nil) == 1)).toNat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
