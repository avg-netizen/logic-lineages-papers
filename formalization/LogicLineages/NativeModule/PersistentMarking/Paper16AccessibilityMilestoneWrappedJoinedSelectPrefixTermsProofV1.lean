module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticOwnerChecks
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticPairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen target SHA-256 95cfed6b4d442589c13f9476ac9577acab1253f9fbc01a6e1d85f4cc19311bab. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne exactPredecessorEvaluation)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticOwnerChecks (exact_ExactArrowPrefix)
open NumberedWindowArithmeticPairChecks (exact_PairInjection)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation compositeTwo)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowOwnerAlgorithm (plan applyCopies owner)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph

theorem exact_SelectPlanPrefixInversion : SelectPlanPrefixInversion := by
  intro domains result σ resultFit
  induction domains generalizing σ with
  | nil => exact ⟨[],σ,rfl,resultFit,rfl⟩
  | cons domain tail ih =>
    cases σ with
    | ground =>
      change NumberedWindowArithmeticPair.pair domain (plan result tail).1 + 1 = 0 at resultFit
      omega
    | arrow A C =>
      change NumberedWindowArithmeticPair.pair domain (plan result tail).1 + 1 =
        NumberedWindowArithmeticPair.pair (encodeTy A) (encodeTy C) + 1 at resultFit
      obtain ⟨dom,cod⟩ := (exact_PairInjection domain (plan result tail).1 (encodeTy A) (encodeTy C)).mp
        (Nat.add_right_cancel resultFit)
      obtain ⟨rest,τ,slots,res,typ⟩ := ih C cod
      exact ⟨A :: rest,τ,by simp only [dom,slots,List.map_cons],res,by simp only [ArrowPrefix,typ]⟩

private theorem consEval (p q : Program 3) (xs : List.Vector Nat 3) :
    evaluate (consOf p q) xs = NumberedWindowPairAlgorithm.pair (evaluate p xs) (evaluate q xs) + 1 := by
  rw [consOf,compositeTwo]
  exact consValue _ _

private theorem ownerEval (σ : Ty) (f ann k bs es p r : Nat) :
    evaluate (rawSelectOwnerSeed σ) (packNode 5 [f,ann,k+1,bs,es] ::ᵥ p ::ᵥ r ::ᵥ nil) =
      owner f k bs es (encodeTy σ) := by
  let xs : List.Vector Nat 3 := packNode 5 [f,ann,k+1,bs,es] ::ᵥ p ::ᵥ r ::ᵥ nil
  have head : xs.get 0 = packNode 5 [f,ann,k+1,bs,es] := rfl
  have reads (i : Nat) : evaluate (frameSlot i 0) xs = ([f,ann,k+1,bs,es].drop i).headD 0 := by
    rw [frameSlot,atSlot,head,fieldPacked]
  have label : evaluate (Program.composition predecessor ![frameSlot 2 0]) xs = k := by
    rw [evaluate,vectorOne]
    change evaluate predecessor (evaluate (frameSlot 2 0) xs ::ᵥ nil) = k
    rw [reads 2,exactPredecessorEvaluation]
    rfl
  have zero : evaluate (constantZero 3) xs = 0 := rfl
  change evaluate (rawSelectOwnerSeed σ) xs = _
  simp only [rawSelectOwnerSeed,consEval,literalEvaluation,label,zero,reads,owner,packNode,pack]
  rfl

theorem exact_RawSelectPrefixValues : RawSelectPrefixValues := by
  intro domains τ fn f ann k bs es picked payload r tape ready
  induction domains generalizing fn picked with
  | nil => exact ready
  | cons σ rest ih =>
    let next := rawSelectApplyStep σ (ArrowPrefix rest τ) fn
    let expanded := packNode 6 [encodeTy σ,encodeTy (ArrowPrefix rest τ),picked,owner f k bs es (encodeTy σ)]
    have new : evaluate next tape = expanded := by
      have copy := ownerEval σ f ann k bs es payload r
      have zero : evaluate (constantZero 3) tape = 0 := rfl
      simp only [next,rawSelectApplyStep,consEval,literalEvaluation,ready,expanded,packNode,pack,zero]
      rw [show evaluate (rawSelectOwnerSeed σ) tape = _ from copy]
    change evaluate (rawSelectApplyPrefix τ next rest) tape =
      applyCopies f k bs es
        (packNode 6 [encodeTy σ,(plan (encodeTy τ) (rest.map encodeTy)).1,picked,owner f k bs es (encodeTy σ)])
        (plan (encodeTy τ) (rest.map encodeTy)).2
    rw [exact_ExactArrowPrefix rest τ]
    exact ih next expanded new

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consOnTape (p q : Program 3) (a b : OTerm α) (xs : Fin 3 → OTerm α)
    (h : D B Γ (programGraph p a xs)) (t : D B Γ (programGraph q b xs)) :
    D B Γ (programGraph (consOf p q) (rawCons a b) xs) := by
  change D B Γ (programGraph (.composition fieldCons (Fin.cons p (Fin.cons q Fin.elim0))) (rawCons a b) xs)
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0)) (rawCons a b) xs ![a,b] (consGraph a b)
  exact fun i => Fin.cases h (Fin.cases t (fun n => Fin.elim0 n)) i

private theorem ownerOnTape (σ : Ty) (q p r f ann k bs es : OTerm α)
    (source : D B Γ (eqn q (labelOutput f ann (suc k) bs es))) :
    D B Γ (programGraph (rawSelectOwnerSeed σ) (rawSelectOwnerTerm f k bs es σ) ![q,p,r]) := by
  let xs : Fin 3 → OTerm α := ![q,p,r]
  let node := labelOutput f ann (suc k) bs es
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc k,bs,es] (literalGraph 5 ![node])).2
  have got (i : Nat) (value : OTerm α)
      (seen : D B Γ (NumberedWindowInternalSparsePathEnvelopeTargets.unary (field i) value node)) :
      D B Γ (programGraph (frameSlot i 0) value xs) :=
    onTape (field i) 0 value xs (exchangeImageUnaryTape (field i) node q value (source.map symm) seen)
  have label : D B Γ (programGraph (.composition predecessor ![frameSlot 2 0]) k xs) := by
    apply compositionValue predecessor ![frameSlot 2 0] k xs ![suc k] (predecessorSuccessor k)
    intro i
    obtain rfl := Fin.eq_zero i
    exact got 2 (suc k) fields.2.2.1
  exact consOnTape _ _ _ _ xs (literalGraph 5 xs)
    (consOnTape _ _ _ _ xs (got 0 f fields.1)
      (consOnTape _ _ _ _ xs (literalGraph (encodeTy σ) xs)
        (consOnTape _ _ _ _ xs label
          (consOnTape _ _ _ _ xs (got 3 bs fields.2.2.2.1)
            (consOnTape _ _ _ _ xs (got 4 es fields.2.2.2.2.1) (constantZeroValue xs))))))

theorem exact_RawSelectPrefixGraphs : RawSelectPrefixGraphs := by
  intro domains τ fn B α Γ q p r f ann k bs es picked tape source held
  induction domains generalizing fn picked with
  | nil => exact held
  | cons σ rest ih =>
    let co := ArrowPrefix rest τ
    let next := rawSelectApplyStep σ co fn
    let expanded := rawSelectApplyTerm σ co picked (rawSelectOwnerTerm f k bs es σ)
    have there : D B Γ (programGraph next expanded tape) :=
      consOnTape _ _ _ _ tape (literalGraph 6 tape)
        (consOnTape _ _ _ _ tape (literalGraph (encodeTy σ) tape)
          (consOnTape _ _ _ _ tape (literalGraph (encodeTy co) tape)
            (consOnTape _ _ _ _ tape held
              (consOnTape _ _ _ _ tape (ownerOnTape σ q p r f ann k bs es source) (constantZeroValue tape)))))
    exact ih next expanded there

#print axioms exact_SelectPlanPrefixInversion
#print axioms exact_RawSelectPrefixValues
#print axioms exact_RawSelectPrefixGraphs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsProofV1
