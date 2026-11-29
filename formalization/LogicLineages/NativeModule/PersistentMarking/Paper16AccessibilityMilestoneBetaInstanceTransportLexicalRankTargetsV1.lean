module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalUnpair (left right)
open ID1Completion.InternalApplicationCertificateConstructors (pairOf)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (after)

def lexicalColumn (term : Bool) : Program 1 := if term then left else right

def lexicalColumnStage {arity : Nat} (term : Bool) (termRow argsRow : Program arity) : Program arity :=
  if term then termRow else argsRow

def NativePairProjection : Prop :=
  ∀ (term : Bool) (arity : Nat) (L R : Program arity)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (tape : Fin arity → OTerm α) (value : OTerm α),
    D B Γ (programGraph (after (lexicalColumn term) (pairOf L R)) value tape) ↔
    D B Γ (programGraph (lexicalColumnStage term L R) value tape)

def LexicalRankProjection : Prop :=
  ∀ (term : Bool) (Base : Program 2) (L R : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (prior old value : OTerm α),
    let step := pairOf L R
    D B Γ (programGraph (scratchTable Base step) old ![prior,z,z]) →
    (D B Γ (unary (after (lexicalColumn term) (selectedRawRow Base step)) value (suc prior)) ↔
      D B Γ (programGraph (lexicalColumnStage term L R) value ![prior,old,z,z]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1
