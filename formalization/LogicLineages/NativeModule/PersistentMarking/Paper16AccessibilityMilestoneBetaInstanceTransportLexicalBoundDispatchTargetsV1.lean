module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)

def OpenLexicalPositiveRun {α : Type} (U : Program 3) (B : Positive (Fin 1))
    (Γ : List (Formula α)) (arg depth raw : OTerm α) (goal : Formula α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    D B Δ (programGraph U (suc image) ![arg.relabel j,depth.relabel j,raw.relabel j]) →
    D B Δ (goal.relabel j)

def OpenLexicalBoundDispatch : Prop :=
  ∀ (F Decl TV HV : Program 1) (U : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (tag arity : Nat) (fields : List (OTerm α))
    (arg depth : OTerm α) (goal : Formula α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let H := lexicalInstanceShift F Decl TV HV
    let raw := rawCons (numeral tag) (packedBody fields)
    (tag,arity) ∈ layout → fields.length = arity →
    D B Γ (unary V (suc z) arg) → D B Γ (unary V (suc z) raw) →
    (tag ≠ 0 → tag ≠ 1 → tag ≠ 3 → OpenLexicalPositiveRun U B Γ arg depth raw goal → D B Γ goal) →
    OpenLexicalPositiveRun (singletonBound V H U) B Γ arg depth raw goal →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchTargetsV1
