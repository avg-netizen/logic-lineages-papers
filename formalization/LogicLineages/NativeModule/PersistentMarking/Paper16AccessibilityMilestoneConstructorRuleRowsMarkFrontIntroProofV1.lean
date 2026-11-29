module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroTargetsV1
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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroProofV1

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
open ID1Completion.InternalTagArithmeticSupportProof (trans addZero addSucc congSuc)
open ID1Completion.InternalLessThanSupportProof (acceptOfGap)
open NumberedWindowInternalSparseRawFunctionFrame (sameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem packedAt (tag : Nat) (fields : List (OTerm α)) :
    let raw := rawCons (numeral tag) (packedBody fields)
    Nonempty (Derivation B Γ (unary (nodeGood (literal 1 tag) fields.length) (suc z) raw)) ∧
      Reports B Γ raw cellTail fields :=
  packedNode (literal 1 tag) (numeral tag) fields (literalGraph tag ![_])

private theorem chain (xs : Fin 3 → OTerm α) (p q : Program 3)
    (left : Nonempty (Derivation B Γ (programGraph p (suc z) xs)))
    (right : Nonempty (Derivation B Γ (programGraph q (suc z) xs))) :
    Nonempty (Derivation B Γ (programGraph (conjunction p q) (suc z) xs)) :=
  conjunctionAccept p q xs left right

private theorem matchField (p q : Program 3) (xs : Fin 3 → OTerm α) (x : OTerm α)
    (hp : Nonempty (Derivation B Γ (programGraph p x xs)))
    (hq : Nonempty (Derivation B Γ (programGraph q x xs))) :
    Nonempty (Derivation B Γ (programGraph (.composition equalityTest ![p,q]) (suc z) xs)) := by
  apply compositionValue equalityTest ![p,q] (suc z) xs ![x,x] (equalitySelf x)
  exact fun j => Fin.cases hp (Fin.cases hq (fun n => Fin.elim0 n)) j

theorem exact_MarkLowerFrontIntro : MarkLowerFrontIntro := by
  intro leaves B α Γ f ty k bs es xm xl
  constructor
  · intro original
    have source := packedAt (B := B) (Γ := Γ) 4 [f,bs]
    have target := packedAt (B := B) (Γ := Γ) 5 [f,ty,k,bs,z]
    have witness := packedAt (B := B) (Γ := Γ) 0 [k]
    have matchHead : Nonempty (Derivation B Γ (programGraph (sameSlot 0) (suc z) xm)) :=
      matchField (frameSlot 0 0) (frameSlot 0 2) xm f
        (onTape _ 0 f xm source.2.1) (onTape _ 2 f xm target.2.1)
    have matchBase : Nonempty (Derivation B Γ (programGraph markBase (suc z) xm)) :=
      matchField (frameSlot 1 0) (frameSlot 3 2) xm bs
        (onTape _ 0 bs xm source.2.2.1) (onTape _ 2 bs xm target.2.2.2.2.1)
    have matchLabel : Nonempty (Derivation B Γ (programGraph markLabel (suc z) xm)) :=
      matchField (frameSlot 0 1) (frameSlot 2 2) xm k
        (onTape _ 1 k xm witness.2.1) (onTape _ 2 k xm target.2.2.2.1)
    have emptyExtras : Nonempty (Derivation B Γ (programGraph markExtras (suc z) xm)) :=
      matchField (frameSlot 4 2) (constantZero 3) xm z
        (onTape _ 2 z xm target.2.2.2.2.2.1) (constantZeroValue xm)
    have sourceShape : Nonempty (Derivation B Γ (programGraph markSource (suc z) xm)) :=
      onTape _ 0 (suc z) xm source.1
    have targetShape : Nonempty (Derivation B Γ (programGraph numberedTarget (suc z) xm)) :=
      onTape _ 2 (suc z) xm target.1
    exact chain xm _ _ original (chain xm _ _ sourceShape (chain xm _ _ targetShape
      (chain xm _ _ matchHead (chain xm _ _ matchBase (chain xm _ _ matchLabel emptyExtras)))))
  · intro original
    have source := packedAt (B := B) (Γ := Γ) 5 [f,ty,suc k,bs,es]
    have target := packedAt (B := B) (Γ := Γ) 5 [f,ty,k,bs,es]
    have matchHead : Nonempty (Derivation B Γ (programGraph (sameSlot 0) (suc z) xl)) :=
      matchField (frameSlot 0 0) (frameSlot 0 2) xl f
        (onTape _ 0 f xl source.2.1) (onTape _ 2 f xl target.2.1)
    have matchType : Nonempty (Derivation B Γ (programGraph (sameSlot 1) (suc z) xl)) :=
      matchField (frameSlot 1 0) (frameSlot 1 2) xl ty
        (onTape _ 0 ty xl source.2.2.1) (onTape _ 2 ty xl target.2.2.1)
    have matchBase : Nonempty (Derivation B Γ (programGraph (sameSlot 3) (suc z) xl)) :=
      matchField (frameSlot 3 0) (frameSlot 3 2) xl bs
        (onTape _ 0 bs xl source.2.2.2.2.1) (onTape _ 2 bs xl target.2.2.2.2.1)
    have matchExtras : Nonempty (Derivation B Γ (programGraph (sameSlot 4) (suc z) xl)) :=
      matchField (frameSlot 4 0) (frameSlot 4 2) xl es
        (onTape _ 0 es xl source.2.2.2.2.2.1) (onTape _ 2 es xl target.2.2.2.2.2.1)
    have lower : Nonempty (Derivation B Γ (programGraph lowerLabel (suc z) xl)) := by
      apply compositionValue ltTest ![frameSlot 2 2,frameSlot 2 0] (suc z) xl ![k,suc k]
        (acceptOfGap k (suc k) z ⟨trans (addSucc k z) (congSuc (addZero k))⟩)
      exact fun j => Fin.cases (onTape _ 2 k xl target.2.2.2.1)
        (Fin.cases (onTape _ 0 (suc k) xl source.2.2.2.1) (fun n => Fin.elim0 n)) j
    have sourceShape : Nonempty (Derivation B Γ (programGraph numberedSource (suc z) xl)) :=
      onTape _ 0 (suc z) xl source.1
    have targetShape : Nonempty (Derivation B Γ (programGraph numberedTarget (suc z) xl)) :=
      onTape _ 2 (suc z) xl target.1
    exact chain xl _ _ original (chain xl _ _ sourceShape (chain xl _ _ targetShape
      (chain xl _ _ matchHead (chain xl _ _ matchType (chain xl _ _ matchBase
        (chain xl _ _ matchExtras lower))))))

#print axioms exact_MarkLowerFrontIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkFrontIntroProofV1
