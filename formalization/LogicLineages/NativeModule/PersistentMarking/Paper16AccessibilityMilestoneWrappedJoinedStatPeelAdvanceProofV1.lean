module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 4d553529f2a16e4db9c8acecb9941b5a1e465dbd190a6e93c6373975f4e67ea2. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consDestruction)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop tickStep)
open NumberedWindowInternalLiteralTickIterationProof (shiftEarly)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted atEndpoint)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelProofV1 (exact_OpenStatMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem peelIterateEq : statPeelIterate = tickLoop statPeelStateStep := by
  have select : (![.projection 1] : Fin 1 → Program 3) = (fun _ => .projection 1) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [statPeelIterate,tickLoop,tickStep,select]

private theorem pairReport (p : Program 2) (state q r out : OTerm α)
    (cells : D B Γ (consGraph state q r))
    (report : D B Γ (programGraph p out ![q,r])) :
    D B Γ (programGraph (onStatPair p) out ![state]) := by
  have views := consDestruction state q r cells
  apply compositionValue p ![headCode,tailCode] out ![state] ![q,r] report
  exact fun i => Fin.cases (andL views) (Fin.cases (andL (andR views)) (fun k => Fin.elim0 k)) i

private theorem bodyField (q d a : OTerm α) (shape : D B Γ (eqn q (rawLambdaTerm d a))) :
    D B Γ (unary (field 1) a q) := by
  let node := rawLambdaTerm d a
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2)
    [d,a] (literalGraph 2 ![node])).2
  exact exchangeImageUnaryTape (field 1) node q a (shape.map symm) fields.2.1

private theorem stepValue (state q r d a b next : OTerm α)
    (cells : D B Γ (consGraph state q r)) (matchedPair : D B Γ (Accepted statMatchingLambda q r))
    (left : D B Γ (eqn q (rawLambdaTerm d a))) (right : D B Γ (eqn r (rawLambdaTerm d b)))
    (nextCell : D B Γ (consGraph next a b)) :
    D B Γ (programGraph statPeelStateStep next ![state]) := by
  let xs : Fin 2 → OTerm α := ![q,r]
  have birth : D B Γ (programGraph statPeeledChildren next xs) := by
    apply compositionValue consCode ![atEndpoint (field 1) 0,atEndpoint (field 1) 1]
      next xs ![a,b] (by simpa only [consGraph,consTape] using nextCell)
    exact fun i => Fin.cases (atEndpointValue _ 0 xs a (bodyField q d a left))
      (Fin.cases (atEndpointValue _ 1 xs b (bodyField r d b right)) (fun e => Fin.elim0 e)) i
  have yes := normalizeAccept (onStatPair statMatchingLambda) ![state]
    (pairReport statMatchingLambda state q r (suc z) cells matchedPair)
  exact successorBranchIntro (normalize (onStatPair statMatchingLambda)) (.projection 0)
    (onStatPair statPeeledChildren) next z ![state] yes
    (pairReport statPeeledChildren state q r next cells birth)

private theorem lambdaEqRename {β : Type} (q d a : OTerm α) (j : α → β) :
    (eqn q (rawLambdaTerm d a)).relabel j = eqn (q.relabel j) (rawLambdaTerm (d.relabel j) (a.relabel j)) := by
  simp only [eqnRelabel,rawLambdaTerm,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

set_option maxHeartbeats 640000 in
theorem exact_OpenStatPeelMatchedAdvance : OpenStatPeelMatchedAdvance := by
  intro B α Γ q r state fuel out goal cells matched run use
  apply exact_OpenStatMatchingLambda B α Γ q r goal matched
  intro β j Δ d a b keep left right
  apply programCases consCode ![a,b] (goal.relabel j)
  intro γ k Ω next stay made
  rw [binaryInputsRename] at made
  let ren := k ∘ j
  have both (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep f h)
  let q' := q.relabel ren
  let r' := r.relabel ren
  let st := state.relabel ren
  let d' := d.relabel k
  let a' := a.relabel k
  let b' := b.relabel k
  let o := out.relabel ren
  let n := fuel.relabel ren
  have qShape := renameInto left k Ω stay
  have rShape := renameInto right k Ω stay
  simp only [lambdaEqRename,Term.relabel_relabel] at qShape rShape
  have current := renameInto cells ren Ω both
  rw [consGraphRename] at current
  have matched' := renameInto matched ren Ω both
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at matched'
  have nextCell : D B Ω (consGraph next a' b') :=
    by simpa only [consGraph,consTape,a',b'] using made
  have qEq : D B Ω (eqn q' (rawLambdaTerm d' a')) := qShape
  have rEq : D B Ω (eqn r' (rawLambdaTerm d' b')) := rShape
  have step := stepValue st q' r' d' a' b' next current matched' qEq rEq nextCell
  have previous := renameInto run ren Ω both
  simp only [programRename,binaryInputsRename,sucRelabel,peelIterateEq] at previous
  have tail : D B Ω (programGraph statPeelIterate o ![n,next]) := by
    rw [peelIterateEq]
    exact shiftEarly statPeelStateStep st next n o step previous
  have result := use γ ren Ω d' a' b' next both qEq rEq nextCell step tail
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenStatPeelMatchedAdvance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceProofV1
