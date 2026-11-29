module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalSparseScalarEdgeOpenChecks (exact_OpenPackedScalarEdge)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2 (exact_AlignLambdaTypes)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowChildProofV1 (exact_OpenFormedLambdaChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem typedBody (s : Settings) (seed : Program 2) (T V TV M : Program 1)
    (ctx bind cod raw : OTerm α)
    (parent : D B Γ (windowAt (joinedAuxiliaryWindow s (formedResultBase s seed T) T V TV M)
      ctx (rawCons bind cod) (lambdaTerm bind raw))) :
    D B Γ (windowGraph (numberedTypeWindow s seed T) (rawCons bind ctx) cod raw) := by
  let W := numberedTypeWindow s seed T
  let goal := windowGraph W (rawCons bind ctx) cod raw
  apply exact_OpenFormedLambdaChild s seed T V TV M B α Γ ctx bind raw (rawCons bind cod) goal parent
  intro β j Δ recovered _ prior
  let ctx' := ctx.relabel j
  let bind' := bind.relabel j
  let cod' := cod.relabel j
  let raw' := raw.relabel j
  have arrow := prior.resultArrow
  rw [rawConsRename] at arrow
  obtain ⟨_,same⟩ := exact_AlignLambdaTypes B β Δ (rawCons bind' cod') bind' recovered bind' cod'
    arrow ⟨refl _⟩
  simp only [goal,windowGraph,programRename,tripleInputsRename,rawConsRename,sucRelabel,zRelabel]
  exact strictWindowTypeMove W (rawCons bind' ctx') recovered cod' raw' same prior.pastWindow

theorem exact_TypedFormedLambdaChildExchange : TypedFormedLambdaChildExchange := by
  intro s seed X T V TV M B α Γ ctx bind cod q r Q left right raw
  let W := numberedTypeWindow s seed T
  let ctx' := rawCons bind ctx
  obtain ⟨source⟩ := typedBody s seed T V TV M ctx bind cod q left
  obtain ⟨target⟩ := typedBody s seed T V TV M ctx bind cod r right
  obtain ⟨accepted⟩ := raw
  obtain ⟨rule⟩ := exact_OpenPackedScalarEdge X W B α Γ ctx' cod q r
  exact ⟨Derivation.implicationElimination (Derivation.conjunctionRight rule)
    (Derivation.conjunctionIntroduction accepted (Derivation.conjunctionIntroduction source target))⟩

#print axioms exact_TypedFormedLambdaChildExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeProofV1
