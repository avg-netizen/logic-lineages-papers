module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchNumericProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickDefinitions

/-! Canonical constructor label guards at arity five, where the original
context and result type remain available to both actual least calls. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)

def endpointAddress (L : Program 3) (side : Fin 5) : Program 5 :=
  let selected : Program 5 := .composition L ![.projection 0,.projection 1,.projection side]
  .composition addressEmitter ![.projection 0,.projection 1,afterPredecessor selected]

def atCanonicalEndpoints (L : Program 3) (test : Program 2) : Program 5 :=
  .composition test ![endpointAddress L 4,endpointAddress L 2]

def rawRootAt (tag arity : Nat) : Program 5 :=
  .composition (conjunction rootTest (rootCall (guard tag arity)))
    ![.projection 2,.projection 3,.projection 4]

def expectedLabelEarlier (Q : ConstructorPrograms) : Program 2 :=
  conjunction (rankSame Q) (conjunction (baseSame Q) labelEarlier)

def emptyScratchTest (scratch : Program 1) : Program 1 :=
  .composition equalityTest ![scratch,constantZero 1]

def canonicalMark (i : Program 1) (slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms) : Program 2 :=
  conjunction (expectedLabelEarlier Q)
    (conjunction (compareValues equalityTest (scratchBag i slotLeast types false))
      (atEndpoint (emptyScratchTest (scratchBag i slotLeast types true)) 0))

def canonicalLower (i : Program 1) (slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms) : Program 2 :=
  conjunction (expectedLabelEarlier Q)
    (conjunction (compareValues equalityTest (scratchBag i slotLeast types false))
      (compareValues equalityTest (scratchBag i slotLeast types true)))

def guardLabelRaw (i : Program 1) (L slotLeast : Program 3) (types : List Nat)
    (Q : ConstructorPrograms) (raw : Program 5) : Program 5 :=
  conjunction raw
    (conjunction
      (branch (rawRootAt 0 1) (literal 5 1) (atCanonicalEndpoints L (canonicalMark i slotLeast types Q)))
      (branch (rawRootAt 1 0) (literal 5 1) (atCanonicalEndpoints L (canonicalLower i slotLeast types Q))))

def CanonicalLabelsFromRaw : Prop :=
  ∀ (i : Program 1) (L slotLeast : Program 3) (types : List Nat) (Q : ConstructorPrograms) (raw : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
    Nonempty (Derivation B Γ (programGraph (guardLabelRaw i L slotLeast types Q raw) (suc z) ![ctx,ty,q,w,r])) →
    Nonempty (Derivation B Γ (programGraph L (suc src) ![ctx,ty,q])) →
    Nonempty (Derivation B Γ (programGraph L (suc dst) ![ctx,ty,r])) →
    Nonempty (Derivation B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) ∧
    (Nonempty (Derivation B Γ (programGraph (rawRootAt 0 1) (suc z) ![ctx,ty,q,w,r])) →
      Nonempty (Derivation B Γ (Accepted (canonicalMark i slotLeast types Q)
        (addressTerm ctx ty dst) (addressTerm ctx ty src)))) ∧
    (Nonempty (Derivation B Γ (programGraph (rawRootAt 1 0) (suc z) ![ctx,ty,q,w,r])) →
      Nonempty (Derivation B Γ (Accepted (canonicalLower i slotLeast types Q)
        (addressTerm ctx ty dst) (addressTerm ctx ty src))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
