module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnSubsetCanonicalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof

/-! Internal arithmetic proof against frozen target
`8f1e444421d5b6d786f598ac66fd31950656999a8594a56dc47487eb2df49f3b`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans strictWeakTrans orderRight)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalUnpairArithmeticProof (notLessWeak)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralHeaderLeastOpenProof (exact_OpenLiteralHeaderLeastReport)
open NumberedWindowInternalLiteralApplicationLeastDecoratorProof (OpenDecorator)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
  (fullAuxiliaryDecorator exact_FullAuxiliaryDecoratorOpen)
open NumberedWindowInternalLiteralLeastOnSubsetCanonicalProof (exact_OpenLeastOnNoGreaterThanSeed)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawCoordinate rawDepth rawDepthAt)
open Paper16AccessibilityMilestoneRawDepthChildTargetsV1

attribute [local irreducible] programGraph

private theorem coordinateReports {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (n q raw : OTerm α) (report : Nonempty (Derivation B Γ (unary rawLeast raw q))) :
    ∀ i : Fin 2, Nonempty (Derivation B Γ
      (programGraph ((![rawCoordinate, .projection 0] : Fin 2 → Program 2) i)
        ((![raw, n] : Fin 2 → OTerm α) i) ![n, q])) := by
  have coordinate : Nonempty (Derivation B Γ (programGraph rawCoordinate raw ![n, q])) := by
    apply compositionValue rawLeast (fun _ : Fin 1 => .projection 1) raw ![n, q] ![q] report
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 ![n, q]
  intro i
  exact Fin.cases coordinate (Fin.cases (projectionValue 0 ![n, q]) (fun k => Fin.elim0 k)) i

theorem exact_DepthAtRawCoordinate : DepthAtRawCoordinate := by
  intro B α Γ n q raw report
  have coordinates := coordinateReports n q raw report
  constructor
  · intro depth
    exact lessOfAcceptance raw n
      (compositionRecover ltTest ![rawCoordinate, .projection 0] (suc z)
        ![n, q] ![raw, n] depth coordinates)
  · intro below
    exact compositionValue ltTest ![rawCoordinate, .projection 0] (suc z)
      ![n, q] ![raw, n] (acceptOfLess raw n below) coordinates

theorem exact_FilteredLeastRawBound : FilteredLeastRawBound := by
  intro C Base s B α Γ ctx ty seed child selected
  let L := packedLeastOn C (recursiveTypedMemo Base) s
  obtain ⟨atomic⟩ := exact_OpenAtomicLeastReport (headerLeast (fullAuxiliaryDecorator L))
    ctx ty seed child selected
  obtain ⟨header⟩ := exact_OpenLiteralHeaderLeastReport (fullAuxiliaryDecorator L)
    ctx ty seed child ⟨Derivation.conjunctionLeft atomic⟩
  have bare : Nonempty (Derivation B Γ
      (leastOnGraph C (recursiveTypedMemo Base) s ctx ty seed child)) :=
    exact_FullAuxiliaryDecoratorOpen.erase L B α Γ ctx ty seed child
      ⟨Derivation.conjunctionLeft header⟩
  exact notLessWeak seed child
    (exact_OpenLeastOnNoGreaterThanSeed C (recursiveTypedMemo Base) s ctx ty seed child bare)

private theorem belowPackedBody {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (fields : List (OTerm α)) (child : OTerm α) (member : child ∈ fields) :
    Nonempty (Derivation B Γ (ltF child (packedBody fields))) := by
  induction fields with
  | nil => simp at member
  | cons field rest ih =>
    change Nonempty (Derivation B Γ (ltF child (rawCons field (packedBody rest))))
    obtain ⟨head, tail⟩ := exact_OpenRawConsBounds B α Γ field (packedBody rest)
    rcases List.mem_cons.mp member with same | inRest
    · subst child
      exact head
    · exact strictTrans child (packedBody rest) (rawCons field (packedBody rest)) (ih inRest) tail

theorem exact_PackedRawFieldBound : PackedRawFieldBound := by
  intro B α Γ tag fields child member
  exact strictTrans child (packedBody fields) (rawCons tag (packedBody fields))
    (belowPackedBody fields child member) (exact_OpenRawConsBounds B α Γ tag (packedBody fields)).2

theorem exact_PackedRawListFieldBound : PackedRawListFieldBound := by
  intro B α Γ tag fields args child slot member
  exact strictTrans child (packedBody args) (rawCons tag (packedBody fields))
    (belowPackedBody args child member)
    (exact_PackedRawFieldBound B α Γ tag fields (packedBody args) slot)

theorem exact_FilteredLeastChildDepth : FilteredLeastChildDepth := by
  intro C Base s B α Γ n q a ctx ty seed child parent depth rawParent rawChild selected field
  have weak := exact_FilteredLeastRawBound C Base s B α Γ ctx ty seed child selected
  have smaller : Nonempty (Derivation B Γ (ltF child parent)) :=
    weakStrictTrans child seed parent weak field
  have upper := (exact_DepthAtRawCoordinate B α Γ (suc n) q parent rawParent).mp depth
  exact (exact_DepthAtRawCoordinate B α Γ n a child rawChild).mpr
    (strictWeakTrans child parent n smaller upper)

theorem exact_FilteredLeastPackedChildDepth : FilteredLeastPackedChildDepth := by
  intro C Base s B α Γ n q a ctx ty tag seed child parent fields member
    depth rawParent rawChild selected packed
  obtain ⟨shape⟩ := packed
  obtain ⟨below⟩ := exact_PackedRawFieldBound B α Γ tag fields seed member
  exact exact_FilteredLeastChildDepth C Base s B α Γ n q a ctx ty seed child parent
    depth rawParent rawChild selected ⟨orderRight seed (symm shape) below⟩

#print axioms exact_DepthAtRawCoordinate
#print axioms exact_FilteredLeastRawBound
#print axioms exact_PackedRawFieldBound
#print axioms exact_PackedRawListFieldBound
#print axioms exact_FilteredLeastChildDepth
#print axioms exact_FilteredLeastPackedChildDepth

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
