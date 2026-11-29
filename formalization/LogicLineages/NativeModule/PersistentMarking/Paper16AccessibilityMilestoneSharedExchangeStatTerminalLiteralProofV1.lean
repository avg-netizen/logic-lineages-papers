module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalLiteralProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionRight)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem binaryValue (C P Q : Program 2) (xs : Fin 2 → OTerm α) (a b : OTerm α)
    (checked : D B Γ (programGraph C (suc z) ![a,b]))
    (left : D B Γ (programGraph P a xs)) (right : D B Γ (programGraph Q b xs)) :
    D B Γ (programGraph (.composition C ![P,Q]) (suc z) xs) := by
  apply compositionValue C ![P,Q] (suc z) xs ![a,b] checked
  intro i
  exact Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i

private theorem fieldEqual (xs : Fin 2 → OTerm α) (i j : Nat) (value : OTerm α)
    (a : D B Γ (unary (field i) value (xs 0)))
    (b : D B Γ (unary (field j) value (xs 1))) :
    D B Γ (programGraph (statEndpointEqual i j) (suc z) xs) :=
  binaryValue equalityTest (atEndpoint (field i) 0) (atEndpoint (field j) 1) xs value value
    (equalitySelf value) (atEndpointValue _ 0 xs value a) (atEndpointValue _ 1 xs value b)

private theorem both (xs : Fin 2 → OTerm α) {P Q : Program 2}
    (a : D B Γ (programGraph P (suc z) xs)) (b : D B Γ (programGraph Q (suc z) xs)) :
    D B Γ (programGraph (conjunction P Q) (suc z) xs) :=
  conjunctionAccept P Q xs a b

private theorem literalMark (Decl : Program 1) (head stored stamp base : OTerm α)
    (declared : D B Γ (unary Decl stored head)) :
    D B Γ (Accepted (statAtomicOrdinary Decl) (markInput head base) (labelOutput head stored stamp base z)) := by
  let q := markInput head base
  let r := labelOutput head stored stamp base z
  let xs : Fin 2 → OTerm α := ![q,r]
  have a := packedNode (body:=B) (Γ:=Γ) (literal 1 4) (numeral 4) [head,base] (literalGraph 4 ![q])
  have b := packedNode (body:=B) (Γ:=Γ) (literal 1 5) (numeral 5) [head,stored,stamp,base,z] (literalGraph 5 ![r])
  have headQ := atEndpointValue (header 4 2) 0 xs (suc z) a.1
  have headR := atEndpointValue (header 5 5) 1 xs (suc z) b.1
  have sameHead := fieldEqual xs 0 0 head a.2.1 b.2.1
  have sameBase := fieldEqual xs 1 3 base a.2.2.1 b.2.2.2.2.1
  have actualDecl := makeUnary Decl (field 0) stored q head declared a.2.1
  have sameTy := binaryValue equalityTest (atEndpoint (applyUnary Decl (field 0)) 0)
    (atEndpoint (field 1) 1) xs stored stored (equalitySelf stored)
    (atEndpointValue _ 0 xs stored actualDecl) (atEndpointValue _ 1 xs stored b.2.2.1)
  have empty := binaryValue equalityTest (atEndpoint (field 4) 1) (constantZero 2) xs z z
    (equalitySelf z) (atEndpointValue _ 1 xs z b.2.2.2.2.2.1) (constantZeroValue xs)
  exact both xs headQ (both xs headR (both xs sameHead (both xs sameTy (both xs sameBase empty))))

private theorem literalLower (head stored low high base extras : OTerm α)
    (less : D B Γ (ltF low high)) :
    D B Γ (Accepted statAtomicNumbered (labelOutput head stored high base extras)
      (labelOutput head stored low base extras)) := by
  let q := labelOutput head stored high base extras
  let r := labelOutput head stored low base extras
  let xs : Fin 2 → OTerm α := ![q,r]
  have a := packedNode (body:=B) (Γ:=Γ) (literal 1 5) (numeral 5) [head,stored,high,base,extras]
    (literalGraph 5 ![q])
  have b := packedNode (body:=B) (Γ:=Γ) (literal 1 5) (numeral 5) [head,stored,low,base,extras]
    (literalGraph 5 ![r])
  have headQ := atEndpointValue (header 5 5) 0 xs (suc z) a.1
  have headR := atEndpointValue (header 5 5) 1 xs (suc z) b.1
  have sameHead := fieldEqual xs 0 0 head a.2.1 b.2.1
  have sameType := fieldEqual xs 1 1 stored a.2.2.1 b.2.2.1
  have sameBase := fieldEqual xs 3 3 base a.2.2.2.2.1 b.2.2.2.2.1
  have sameExtra := fieldEqual xs 4 4 extras a.2.2.2.2.2.1 b.2.2.2.2.2.1
  have decreases := binaryValue ltTest (atEndpoint (field 2) 1) (atEndpoint (field 2) 0) xs low high
    (acceptOfLess low high less)
    (atEndpointValue _ 1 xs low b.2.2.2.1) (atEndpointValue _ 0 xs high a.2.2.2.1)
  exact both xs headQ (both xs headR (both xs sameHead (both xs sameType
    (both xs decreases (both xs sameBase sameExtra)))))

set_option maxHeartbeats 250000 in
theorem exact_StatTerminalLiteralIntro : StatTerminalLiteralIntro := by
  intro Decl B α Γ head stored stamp high base extras
  constructor
  · intro declared
    exact exact_ExchangeDisjunctionLeft B α Γ _ _ (literalMark Decl head stored stamp base declared)
  · intro decreases
    exact exact_ExchangeDisjunctionRight B α Γ _ _ (literalLower head stored stamp high base extras decreases)

#print axioms exact_StatTerminalLiteralIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalLiteralProofV1
