module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets

/-! Type-guard the slot least query before selecting a constructor
argument address. A type-mismatched seed may still have a least run
by the identity branch of the unguarded class search. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1 (BagAccessRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument coordinateBag)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowApp)

/-- Tape is [context, child result type, original child seed]. -/
def guardedChildLeast (W L : Program 3) : Program 3 :=
  branch (normalize W) (constantZero 3) L

def GuardedChildLeastRows : Prop :=
  ∀ (W L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (k : OTerm α),
    Nonempty (Derivation B Γ (programGraph (guardedChildLeast W L) (suc k) xs)) ↔
      Nonempty (Derivation B Γ (programGraph W (suc z) xs)) ∧
      Nonempty (Derivation B Γ (programGraph L (suc k) xs))

def ConstructorBagAccessRowsAt : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ slotLeast : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms),
    A.probes.applicationGuard = windowApp A → JoinedAt A L₀ U c → CarrierTypingCases A c →
    P.argument = constructorArgument A.scalar slotLeast (K.map encodeTy) →
    Q.base = coordinateBag A.scalar slotLeast (K.map encodeTy) false →
    Q.extras = coordinateBag A.scalar slotLeast (K.map encodeTy) true →
    BagAccessRows A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
