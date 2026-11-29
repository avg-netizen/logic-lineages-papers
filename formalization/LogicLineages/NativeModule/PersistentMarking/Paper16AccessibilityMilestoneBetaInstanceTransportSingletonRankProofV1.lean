module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCodecLaws
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans congSuc addZero addSucc)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalOrderProof (actualOriginalOrderIntroduction)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalAdditionLawsProof (add leftSuccessor)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (addStrictRight)
open ID1Completion.InternalUnpairArithmeticProof (addStrictLeft)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalSquareRootArithmeticSupportProof
  (strictWeakTrans squareStrictMonotonicity orderLeft)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowArithmeticFields (encodeFields encodeNode)
open NumberedWindowArithmeticCodecLaws (pairBounds)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1

private theorem squareLess {x y : Nat} (small : x < y) : x*x < y*y :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt small))
    (Nat.mul_lt_mul_of_pos_right small (Nat.zero_lt_of_lt small))

private theorem lambdaRoom (domain child : Nat) : child + 3 ≤ packNode 2 [domain,child] := by
  rw [← exact_ExactTaggedNodeCodec.1]
  let one := encodeFields [child]
  let two := encodeFields [domain,child]
  have leg₁ : child + 1 ≤ one := Nat.succ_le_succ (pairBounds child 0).1
  have leg₂ : one + 1 ≤ two := Nat.succ_le_succ (pairBounds domain one).2
  have leg₃ : two + 1 ≤ encodeNode 2 [domain,child] := Nat.succ_le_succ (pairBounds 2 two).2
  omega

theorem exact_SingletonMatrixRank : SingletonMatrixRank := by
  constructor
  · intro depth child parent smaller
    unfold pair
    exact Nat.add_lt_add_right (squareLess (Nat.add_lt_add_left smaller depth)) depth
  · intro depth domain child
    let parent := packNode 2 [domain,child]
    let left := depth + 1 + child
    let right := depth + parent
    have room := lambdaRoom domain child
    have gap : left + 1 < right := by omega
    have one := squareLess (Nat.lt_succ_self left)
    change left*left < (left+1)*(left+1) at one
    have two := squareLess gap
    change left*left + (depth+1) < right*right + depth
    omega

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem nextLess (x y r : OTerm α)
    (left : D B Γ (ltF x y)) (right : D B Γ (ltF y r)) :
    D B Γ (ltF (suc x) r) :=
  strictWeakTrans (suc x) (suc y) r (successorOrder x y left) (successorOrder y r right)

private theorem selfNext (x : OTerm α) : D B Γ (ltF x (suc x)) := by
  apply actualOriginalOrderIntroduction B α Γ x (suc x) z
  rw [onEquality]
  exact ⟨trans (addSucc x z) (congSuc (addZero x))⟩

private theorem openLambdaRoom (domain child : OTerm α) :
    D B Γ (ltF (suc (suc child)) (lambdaTerm domain child)) := by
  let leg₁ := rawCons child z
  let leg₂ := rawCons domain leg₁
  let node := lambdaTerm domain child
  have first := (exact_OpenRawConsBounds B α Γ child z).1
  have second := (exact_OpenRawConsBounds B α Γ domain leg₁).2
  have third := (exact_OpenRawConsBounds B α Γ (numeral 2) leg₂).2
  exact nextLess (suc child) leg₂ node (nextLess child leg₁ leg₂ first second) third

theorem exact_OpenSingletonMatrixRank : OpenSingletonMatrixRank := by
  intro B α Γ
  constructor
  · intro depth child parent smaller
    let left := add depth child
    let right := add depth parent
    have order := addStrictLeft depth child parent smaller
    exact addStrictRight (square left) (square right) depth (squareStrictMonotonicity left right order)
  · intro depth domain child
    let raw := lambdaTerm domain child
    let left := add (suc depth) child
    let right := add depth raw
    have space : D B Γ (ltF (add depth (suc (suc child))) right) :=
      addStrictLeft depth (suc (suc child)) raw (openLambdaRoom domain child)
    have relate : Derivation B Γ (eqn (add depth (suc (suc child))) (suc left)) :=
      trans (addSucc depth (suc child))
        (congSuc (trans (addSucc depth child) (symm (leftSuccessor depth child))))
    obtain ⟨space⟩ := space
    have room : D B Γ (ltF (suc left) right) := ⟨orderLeft right relate space⟩
    have smaller : D B Γ (ltF (square left) (square (suc left))) :=
      squareStrictMonotonicity left (suc left) (selfNext left)
    have larger := squareStrictMonotonicity (suc left) right room
    have sq := nextLess (square left) (square (suc left)) (square right) smaller larger
    obtain ⟨shifted⟩ := addStrictRight (suc (square left)) (square right) depth sq
    have same : Derivation B Γ (eqn (add (suc (square left)) depth) (pairTerm (suc depth) child)) :=
      trans (leftSuccessor (square left) depth) (symm (addSucc (square left) depth))
    exact ⟨orderLeft (pairTerm depth raw) same shifted⟩

#print axioms exact_SingletonMatrixRank
#print axioms exact_OpenSingletonMatrixRank

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
