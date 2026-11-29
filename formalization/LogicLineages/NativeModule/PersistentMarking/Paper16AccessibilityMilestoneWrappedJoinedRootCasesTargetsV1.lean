module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafDefinitions

/-! Exact physical root-case opening for an accepted guarded strict-dual
checker. It keeps the original witness and selected rule payload reports. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)

def OpenStrictDualRootPayloadCases : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (other : Program 3)
    (rawBase base : Program 2) (rawT V T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α) (goal : Formula α),
    D B Γ (programGraph (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (bit rootTest ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (tag arity : Nat) (payload : OTerm β) (fields : List (OTerm β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (tag,arity) ∈ shapes → fields.length = arity →
      D B Δ (eqn (w.relabel j) (rootWitnessTerm payload)) →
      D B Δ (programGraph (frameSlot 0 1) payload ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (eqn payload (rawCons (numeral tag) (packedBody fields))) →
      D B Δ (bit (guard tag arity) ![q.relabel j,payload,r.relabel j]) →
      D B Δ (bit (leafAtAuxiliary leaf tag) ![q.relabel j,payload,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesTargetsV1
