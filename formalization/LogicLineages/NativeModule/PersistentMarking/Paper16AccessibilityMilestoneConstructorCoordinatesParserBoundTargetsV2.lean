module

public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedListTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open SourceComputabilityFormulaSupportProof (allOne)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def atOutput {α : Type} (raw seed code : OTerm α) : Formula α :=
  (unary parsedPayload code raw ⊓ memberGraph code seed).imp (ltF seed raw)

def allOutputsBody {α : Type} (raw seed : OTerm α) : Formula (α ⊕ Fin 1) :=
  atOutput (raw.relabel Sum.inl) (seed.relabel Sum.inl) (.var (.inr 0))

def allOutputs {α : Type} (raw seed : OTerm α) : Formula α :=
  allOne (allOutputsBody raw seed)

def motive {α : Type} (seed : OTerm α) : Formula (α ⊕ Fin 1) :=
  allOutputs (.var (.inr 0)) (seed.relabel Sum.inl)

/-- Every observed member of the actual parser output strictly precedes the
sparse raw code being parsed, including when the raw code is symbolic. -/
def ParserMemberBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (raw code seed : OTerm α),
    Nonempty (Derivation B Γ (unary parsedPayload code raw)) →
    Nonempty (Derivation B Γ (memberGraph code seed)) →
    Nonempty (Derivation B Γ (ltF seed raw))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
