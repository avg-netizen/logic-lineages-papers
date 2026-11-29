module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! The atomic and lambda branches of the structural shape dispatcher
from literal carrier reports on the same chosen window. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (atomSource)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

def StoredAtomFromCarrierFields : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1) (tag arity : Nat),
    tag ≠ 6 → StoredTypeLeaf tag arity base →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (q ctx ty raw stored : OTerm α) (fields : List (OTerm α)),
      Nonempty (Derivation B Γ (addressReport q ctx ty raw)) →
      Nonempty (Derivation B Γ (headerAt tag arity raw)) →
      Nonempty (Derivation B Γ (unary (field 0) stored raw)) →
      Nonempty (Derivation B Γ (eqn raw (rawCons (numeral tag) (packedBody fields)))) →
      Nonempty (Derivation B Γ (windowAt (joinedAuxiliaryWindow s base T V TV baseM) ctx ty raw)) →
      Nonempty (Derivation B Γ (atom (atomSource tag arity) q))

def PackedLambdaIsNonNeutral : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q ctx ty raw : OTerm α) (fields : List (OTerm α)),
    Nonempty (Derivation B Γ (addressReport q ctx ty raw)) →
    Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 2) (packedBody fields)))) →
    Nonempty (Derivation B Γ (atom neutralSource q).not)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAtomTargetsV1
