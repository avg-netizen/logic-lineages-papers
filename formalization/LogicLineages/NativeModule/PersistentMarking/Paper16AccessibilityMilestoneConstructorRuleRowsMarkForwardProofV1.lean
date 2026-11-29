module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (predecessor equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody Reports)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem packedAt (tag : Nat) (fields : List (OTerm α)) :
    let raw := rawCons (numeral tag) (packedBody fields)
    Nonempty (Derivation B Γ (unary (nodeGood (literal 1 tag) fields.length) (suc z) raw)) ∧
      Reports B Γ raw cellTail fields :=
  packedNode (literal 1 tag) (numeral tag) fields (literalGraph tag ![_])

private theorem guardAt (tag arity : Nat) (out : OTerm α) (xs : Fin 3 → OTerm α)
    (report : Nonempty (Derivation B Γ (unary (nodeGood (literal 1 tag) arity) out (xs 1)))) :
    Nonempty (Derivation B Γ (programGraph (guard tag arity) out xs)) := by
  apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] out xs ![xs 1] report
  intro k
  obtain rfl := Fin.eq_zero k
  exact projectionValue 1 xs

private theorem chain (xs : Fin 3 → OTerm α) (p q : Program 3)
    (left : Nonempty (Derivation B Γ (programGraph p (suc z) xs)))
    (right : Nonempty (Derivation B Γ (programGraph q (suc z) xs))) :
    Nonempty (Derivation B Γ (programGraph (conjunction p q) (suc z) xs)) :=
  conjunctionAccept p q xs left right

private theorem emitGraph (head ty label base extras : Program 3) (xs : Fin 3 → OTerm α)
    (f t k bs es : OTerm α)
    (givenHead : Nonempty (Derivation B Γ (programGraph head f xs)))
    (givenType : Nonempty (Derivation B Γ (programGraph ty t xs)))
    (givenLabel : Nonempty (Derivation B Γ (programGraph label k xs)))
    (givenBase : Nonempty (Derivation B Γ (programGraph base bs xs)))
    (givenExtras : Nonempty (Derivation B Γ (programGraph extras es xs))) :
    Nonempty (Derivation B Γ (programGraph (emitNumbered head ty label base extras)
      (labelOutput f t k bs es) xs)) := by
  have empty := constantZeroValue (body := B) (Gamma := Γ) xs
  have e := consOfGraph extras (constantZero 3) es z xs givenExtras empty
  have b := consOfGraph base _ bs _ xs givenBase e
  have l := consOfGraph label _ k _ xs givenLabel b
  have t' := consOfGraph ty _ t _ xs givenType l
  have f' := consOfGraph head _ f _ xs givenHead t'
  exact consOfGraph (literal 3 5) _ (numeral 5) _ xs (literalGraph 5 xs) f'

private theorem checkedResult (result : Program 3) (xs : Fin 3 → OTerm α)
    (report : Nonempty (Derivation B Γ (programGraph result (xs 2) xs))) :
    Nonempty (Derivation B Γ (programGraph (rootExpected result) (suc z) xs)) := by
  apply compositionValue equalityTest ![result,.projection 2] (suc z) xs
    ![xs 2,xs 2] (equalitySelf (xs 2))
  intro k
  exact Fin.cases report (Fin.cases (projectionValue 2 xs) (fun n => Fin.elim0 n)) k

theorem exact_OriginalMarkLowerForward : OriginalMarkLowerForward := by
  intro V D leaves B α Γ f ty k bs es a b q r
  constructor
  · intro src dst declaration
    let xs : Fin 3 → OTerm α := ![q,markPayload k,a]
    have source := packedAt (B := B) (Γ := Γ) 4 [f,bs]
    have witness := packedAt (B := B) (Γ := Γ) 0 [k]
    have head := onTape _ 0 f xs source.2.1
    have base := onTape _ 0 bs xs source.2.2.1
    have label := onTape _ 1 k xs witness.2.1
    have t : Nonempty (Derivation B Γ (programGraph
        (.composition D ![frameSlot 0 0]) ty xs)) := by
      apply compositionValue D ![frameSlot 0 0] ty xs ![f] declaration
      intro j
      obtain rfl := Fin.eq_zero j
      exact head
    have made := emitGraph (frameSlot 0 0) (.composition D ![frameSlot 0 0])
      (frameSlot 0 1) (frameSlot 1 0) (constantZero 3) xs f ty k bs z head t label base
      (constantZeroValue xs)
    have result := checkedResult (markResult D) xs made
    have qShape := onTape _ 0 (suc z) xs source.1
    have wShape := guardAt 0 1 (suc z) xs witness.1
    change Nonempty (Derivation B Γ (programGraph (replaceMarkLeaf V D) (suc z) xs))
    exact chain xs _ _ (onTape V 0 (suc z) xs src) (chain xs _ _ (onTape V 2 (suc z) xs dst)
      (chain xs _ _ wShape (chain xs _ _ qShape result)))
  · intro src dst
    let xs : Fin 3 → OTerm α := ![r,lowerPayload,b]
    have source := packedAt (B := B) (Γ := Γ) 5 [f,ty,suc k,bs,es]
    have witness := packedAt (B := B) (Γ := Γ) 1 []
    have head := onTape _ 0 f xs source.2.1
    have t := onTape _ 0 ty xs source.2.2.1
    have label := onTape _ 0 (suc k) xs source.2.2.2.1
    have base := onTape _ 0 bs xs source.2.2.2.2.1
    have extras := onTape _ 0 es xs source.2.2.2.2.2.1
    have lowered : Nonempty (Derivation B Γ (programGraph
        (.composition predecessor ![frameSlot 2 0]) k xs)) := by
      apply compositionValue predecessor ![frameSlot 2 0] k xs ![suc k] (predecessorSuccessor k)
      intro j
      obtain rfl := Fin.eq_zero j
      exact label
    have positive : Nonempty (Derivation B Γ (programGraph positiveLabel (suc z) xs)) := by
      apply compositionValue ltTest ![constantZero 3,frameSlot 2 0] (suc z) xs ![z,suc k]
        (acceptOfLess z (suc k) (zeroBelowSuccessor k))
      intro j
      exact Fin.cases (constantZeroValue xs) (Fin.cases label (fun n => Fin.elim0 n)) j
    have made := emitGraph (frameSlot 0 0) (frameSlot 1 0)
      (.composition predecessor ![frameSlot 2 0]) (frameSlot 3 0) (frameSlot 4 0) xs
      f ty k bs es head t lowered base extras
    have result := checkedResult lowerResult xs made
    have qShape := onTape _ 0 (suc z) xs source.1
    have wShape := guardAt 1 0 (suc z) xs witness.1
    change Nonempty (Derivation B Γ (programGraph (replaceLowerLeaf V) (suc z) xs))
    exact chain xs _ _ (onTape V 0 (suc z) xs src) (chain xs _ _ (onTape V 2 (suc z) xs dst)
      (chain xs _ _ wShape (chain xs _ _ qShape (chain xs _ _ positive result))))

#print axioms exact_OriginalMarkLowerForward

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardProofV1
