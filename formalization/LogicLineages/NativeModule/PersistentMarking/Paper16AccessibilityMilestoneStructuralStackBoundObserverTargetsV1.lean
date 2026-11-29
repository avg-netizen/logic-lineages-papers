module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundMachineProof
public import LogicLineages.PersistentMarking.NumberedWindowAtomicLeastTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

/-! Exact raw bound occurrence identity through the original typed least. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAtomicLeastTargets (Isolated)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver)
open NumberedWindowInternalLiteralEdgeObserverFitProof (EdgeValueStable)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowScalarAlgorithm (Settings)

def boundStamp : Program 1 := branch boundShape (constantZero 1) .succ
def boundObserver : Program 3 := unaryObserver boundStamp

def NumericBoundIsolation : Prop :=
  ∀ (s : Settings) (Γ : List Nat) (requested q ty i : Nat),
    unpackNode q = some (1,[ty,i]) → Isolated s Γ requested q

def NumericBoundObserverStable : Prop :=
  ∀ (s : Settings), EdgeValueStable s boundObserver

def OpenSelectedBoundIdentity : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty raw result : OTerm α),
    Preserves E boundObserver →
    Nonempty (Derivation B Γ (unary boundShape (suc z) raw)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx ty raw result)) →
    Nonempty (Derivation B Γ (eqn result raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1
