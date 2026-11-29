module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (nodeAtCases)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1 (exact_GuardedHeadRulesOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1 (exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem noRootTrigger (tag arity : Nat) (ctx ty q w r : OTerm α)
    (absent : D B Γ (programGraph rootTest z ![q,w,r])) :
    D B Γ (programGraph (rawRootAt tag arity) z ![ctx,ty,q,w,r]) := by
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let predicate := rootCall (guard tag arity)
  apply compositionValue (conjunction rootTest predicate) ![.projection 2,.projection 3,.projection 4]
    z xs ![q,w,r] (rejectLeft rootTest predicate ![q,w,r] absent)
  intro j
  exact Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 3 xs) (Fin.cases (projectionValue 4 xs) (fun k => Fin.elim0 k))) j

theorem exact_OpenContextualFiveRootWrapper : OpenContextualFiveRootWrapper := by
  intro cv tv i L slot K H Q old test B α Γ ctx ty q w r xs raw
  let inner := guardedHeadRules cv tv i L slot (K.map NumberedWindowArithmeticTyCode.encodeTy) Q old
  let selectTest := compiledSelect i L slot K Q H
  let four := fourHeadRaw cv tv i L slot K H Q old
  have head := exact_GuardedHeadRulesOpen cv tv i L slot
    (K.map NumberedWindowArithmeticTyCode.encodeTy) Q old B α Γ ctx ty q w r
  have selection := exact_SelectRawOpen cv tv selectTest inner B α Γ xs
  have statistics := exact_StatRawOpen cv tv test four B α Γ xs
  constructor
  · intro held
    exact head.1 ((selection.1 (statistics.1 held).1).1)
  · intro noRoot held
    have run := head.2.1 held noRoot
    have selected := selection.2 run (Or.inl (noRootTrigger 2 3 ctx ty q w r noRoot))
    exact statistics.2 selected (Or.inl (noRootTrigger 4 1 ctx ty q w r noRoot))

theorem exact_OpenContextualWitnessNotRoot : OpenContextualWitnessNotRoot := by
  intro tag distinct B α Γ q w r held
  let xs : Fin 3 → OTerm α := ![q,w,r]
  apply nodeAtCases tag 2 1 xs (programGraph rootTest z xs) held
  intro β j Δ fields _ _ shape _
  let g := nodeGood (literal 1 0) 1
  let src := rawCons (numeral tag) (packedBody fields)
  have notTag : D B Δ ((eqn (numeral tag : OTerm β) (numeral 0)).not) :=
    ⟨Derivation.implicationIntroduction
      (numeralNeApply tag 0 distinct (Derivation.hypothesis List.mem_cons_self))⟩
  have reject := nodeTagReject 0 1 (numeral tag) fields (equalityReject _ _ notTag)
  have atWitness := moveUnary g z src (w.relabel j) (shape.map symm) reject
  simp only [xs,programRename,zRelabel,tripleInputsRename]
  exact onTape g 1 z ![q.relabel j,w.relabel j,r.relabel j] atWitness

#print axioms exact_OpenContextualFiveRootWrapper
#print axioms exact_OpenContextualWitnessNotRoot
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesProofV1
