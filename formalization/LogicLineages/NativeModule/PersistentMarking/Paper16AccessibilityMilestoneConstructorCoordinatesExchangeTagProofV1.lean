module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowExchangeAlgorithm (bits row next termNext parts)
open NumberedWindowFieldAlgorithm (unpackNode packNode pack)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalBinaryComposition)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseScalarEdge (exchangeTape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (seedInput)
open Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagTargetsV1

private theorem rawHead {a tag : Nat} {fs : List Nat} (view : unpackNode a = some (tag,fs)) :
    run cellHead a = tag := by
  rw [codeOfNode view]
  exact (headTailOfCell (cellAt tag (pack fs))).1

private theorem sameTag {s : NumberedWindowScalarAlgorithm.Settings} {a b : Nat}
    (yes : (bits s.equivalentHeads a b).1 = true) : run cellHead a = run cellHead b := by
  simp only [bits,row,next,encodedPair,Option.map_some,Option.getD_some,Bool.and_eq_true] at yes
  have moved := yes.2
  unfold termNext at moved
  cases left : unpackNode a with
  | none => simp [left] at moved
  | some src =>
    cases right : unpackNode b with
    | none => simp [left,right] at moved
    | some dst =>
      obtain ⟨u,xs⟩ := src
      obtain ⟨v,ys⟩ := dst
      have align : u = v := by
        by_contra different
        have ne : (u != v) = true := by simp [different]
        simp [left,right,parts,ne] at moved
      rw [rawHead left,rawHead right,align]

theorem exact_TaggedExchangeCalibration : TaggedExchangeCalibration := by
  intro s X fit a b
  let v := a ::ᵥ b ::ᵥ nil
  have tape : List.Vector.ofFn (exchangeTape a b) = v := by rw [vectorTwo]; rfl
  rw [tape,taggedExchange,conjunctionEvaluation]
  have old := fit a b
  rw [tape] at old
  rw [old]
  cases accepted : (bits s.equivalentHeads a b).1 with
  | false => simp
  | true =>
    have shape : evaluate sameRawTag v = 1 := by
      rw [sameRawTag,evalBinaryComposition]
      have left : evaluate (seedInput cellHead 0) v = run cellHead a := by
        rw [seedInput,evaluate,vectorOne]
        rfl
      have right : evaluate (seedInput cellHead 1) v = run cellHead b := by
        rw [seedInput,evaluate,vectorOne]
        rfl
      rw [left,right,exactEqualityEvaluation,if_pos (sameTag (s:=s) accepted)]
    simp [shape]

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readAt (i : Fin 2) (xs : Fin 2 → OTerm α) (h : OTerm α)
    (held : D B Γ (unary cellHead h (xs i))) :
    D B Γ (programGraph (seedInput cellHead i) h xs) := by
  apply compositionValue cellHead (fun _ : Fin 1 => .projection i) h xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

theorem exact_OpenTaggedExchange : OpenTaggedExchange := by
  intro X B α Γ q r h edge src
  apply programCases cellHead ![r] (unary cellHead h r)
  intro β j Δ tag keep dest
  let q' := q.relabel j
  let r' := r.relabel j
  let h' := h.relabel j
  let tape : Fin 2 → OTerm β := ![q',r']
  have moved := renameInto edge j Δ keep
  rw [programRename,binaryInputsRename,sucRelabel,zRelabel] at moved
  obtain ⟨actual⟩ := conjunctionRecover X sameRawTag tape moved
  have source := renameInto src j Δ keep
  rw [unaryRename] at source
  have right : D B Δ (unary cellHead tag r') := by
    have u : (fun k : Fin 1 => ((![r] : Fin 1 → OTerm α) k).relabel j) = ![r'] := by
      funext k
      obtain rfl := Fin.eq_zero k
      rfl
    rw [u] at dest
    exact dest
  have equality : D B Δ (programGraph equalityTest (suc z) ![h',tag]) := by
    apply compositionRecover equalityTest ![seedInput cellHead 0,seedInput cellHead 1]
      (suc z) tape ![h',tag] ⟨Derivation.conjunctionRight actual⟩
    intro k
    exact Fin.cases (readAt 0 tape h' source) (Fin.cases (readAt 1 tape tag right) (fun e => Fin.elim0 e)) k
  obtain ⟨eq⟩ := equalityOfAcceptance h' tag equality
  rw [unaryRename]
  exact outputTransport cellHead tag h' ![r'] ⟨symm eq⟩ right

#print axioms exact_TaggedExchangeCalibration
#print axioms exact_OpenTaggedExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesExchangeTagProofV1
