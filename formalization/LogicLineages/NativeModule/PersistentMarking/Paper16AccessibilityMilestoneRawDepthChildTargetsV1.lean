module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen supporting targets for the structural induction in
`16-persistent-marking-termination-ordering/sections/ordinals.tex`.
The hypotheses are physical graph runs and object arithmetic equations.
The selected output can differ from the raw source field, so the least
bound is kept explicit before composing it with the parent bound. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)

def DepthAtRawCoordinate : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n q raw : OTerm α),
    Nonempty (Derivation B Γ (unary rawLeast raw q)) →
    (Nonempty (Derivation B Γ (rawDepthAt n q)) ↔ Nonempty (Derivation B Γ (ltF raw n)))

/-- An actual selected memo minimum is at most the exact input seed. -/
def FilteredLeastRawBound : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty seed child : OTerm α),
    Nonempty (Derivation B Γ (programGraph (memoFilteredLeast C Base s) (suc child) ![ctx,ty,seed])) →
    Nonempty (Derivation B Γ (ltF child (suc seed)))

/-- Every member of the actual literal field list precedes the raw node. -/
def PackedRawFieldBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : OTerm α) (fields : List (OTerm α)) (child : OTerm α),
    child ∈ fields →
    Nonempty (Derivation B Γ (ltF child (rawCons tag (packedBody fields))))

/-- An argument in a physically packed list field precedes the raw node.
This applies to both base and extra lists, with the same slot test. -/
def PackedRawListFieldBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag : OTerm α) (fields args : List (OTerm α)) (child : OTerm α),
    packedBody args ∈ fields →
    child ∈ args →
    Nonempty (Derivation B Γ (ltF child (rawCons tag (packedBody fields))))

/-- The child address uses the selected output from a seed strictly below
the parent's raw coordinate. Neither address is changed or bounded whole. -/
def FilteredLeastChildDepth : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (n q a ctx ty seed child parent : OTerm α),
    Nonempty (Derivation B Γ (rawDepthAt (suc n) q)) →
    Nonempty (Derivation B Γ (unary rawLeast parent q)) →
    Nonempty (Derivation B Γ (unary rawLeast child a)) →
    Nonempty (Derivation B Γ (programGraph (memoFilteredLeast C Base s) (suc child) ![ctx,ty,seed])) →
    Nonempty (Derivation B Γ (ltF seed parent)) →
    Nonempty (Derivation B Γ (rawDepthAt n a))

/-- Literal field version, with a parent raw coordinate obtained by decoding
the actual address rather than by assuming it already has the desired form. -/
def FilteredLeastPackedChildDepth : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (n q a ctx ty tag seed child parent : OTerm α) (fields : List (OTerm α)),
    seed ∈ fields →
    Nonempty (Derivation B Γ (rawDepthAt (suc n) q)) →
    Nonempty (Derivation B Γ (unary rawLeast parent q)) →
    Nonempty (Derivation B Γ (unary rawLeast child a)) →
    Nonempty (Derivation B Γ (programGraph (memoFilteredLeast C Base s) (suc child) ![ctx,ty,seed])) →
    Nonempty (Derivation B Γ (eqn parent (rawCons tag (packedBody fields)))) →
    Nonempty (Derivation B Γ (rawDepthAt n a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1
