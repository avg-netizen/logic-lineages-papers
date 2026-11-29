module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

/-! Proofs of the `ext` contract (Fable G, 28 November 2026). Composition of the checked open
rules of the three wrappers: `exact_GuardedHeadRulesOpen`, `exact_GuardedHeadRulesAwayFromRoots`,
`exact_SelectRawOpen`, `exact_StatRawOpen`. The two root-rejection lemmas repeat the private
`neverRoot`/`otherRoot` of `ConstructorRuleRowsGuardedRawProofV1` (same proofs). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalEqualityTestProof (rejectForwardOrder rejectBackwardOrder)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft zeroNotOne)
open NumberedWindowInternalSparseRawTick (rootCall rootTest)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1
  (exact_GuardedHeadRulesOpen exact_GuardedHeadRulesAwayFromRoots)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1 (exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andR wk hyp)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem numeralLess (a b : Nat) (less : a < b) :
    Nonempty (Derivation B Γ (ltF (numeral a : OTerm α) (numeral b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => exact zeroBelowSuccessor (numeral b)
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact successorOrder (numeral a) (numeral b) (ih b (Nat.lt_of_succ_lt_succ less))

private theorem framedReject (tag arity : Nat) (ctx ty q w r : OTerm α)
    (run : Nonempty (Derivation B Γ
      (programGraph (conjunction rootTest (rootCall (guard tag arity))) z ![q,w,r]))) :
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) z ![ctx,ty,q,w,r])) := by
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  apply compositionValue (conjunction rootTest (rootCall (guard tag arity)))
    ![.projection 2,.projection 3,.projection 4] z xs ![q,w,r] run
  intro j
  exact Fin.cases (projectionValue 2 xs)
    (Fin.cases (projectionValue 3 xs) (Fin.cases (projectionValue 4 xs) (fun k => Fin.elim0 k))) j

/-- A witness that is not a root witness triggers no guarded root. -/
theorem neverRoot (tag arity : Nat) (ctx ty q w r : OTerm α)
    (no : Nonempty (Derivation B Γ (programGraph rootTest z ![q,w,r]))) :
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) z ![ctx,ty,q,w,r])) :=
  framedReject tag arity ctx ty q w r (rejectLeft rootTest (rootCall (guard tag arity)) ![q,w,r] no)

/-- A root payload with another tag triggers no guarded root of the tag `tag`. -/
theorem otherRoot (tag arity actual : Nat) (different : actual ≠ tag)
    (ctx ty q w r payload : OTerm α) (fields : List (OTerm α))
    (pick : Nonempty (Derivation B Γ (programGraph (frameSlot 0 1) payload ![q,w,r])))
    (packing : Nonempty (Derivation B Γ (eqn payload (rawCons (numeral actual) (packedBody fields))))) :
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) z ![ctx,ty,q,w,r])) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let packed := rawCons (numeral actual) (packedBody fields)
  let rawGuard := nodeGood (literal 1 tag) arity
  let test := guard tag arity
  let cell := Program.composition test ![.projection 0,frameSlot 0 1,.projection 2]
  let full := conjunction rootTest (rootCall test)
  have reject : Nonempty (Derivation B Γ (unary rawGuard z packed)) := by
    rcases Nat.lt_or_gt_of_ne different with before | after
    · exact nodeTagReject tag arity (numeral actual) fields
        (rejectForwardOrder (numeral actual) (numeral tag) (numeralLess actual tag before))
    · exact nodeTagReject tag arity (numeral actual) fields
        (rejectBackwardOrder (numeral actual) (numeral tag) (numeralLess tag actual after))
  have payload' := moveUnary rawGuard z packed payload (packing.map symm) reject
  have rawShape : Nonempty (Derivation B Γ (programGraph test z ![q,payload,r])) := by
    apply compositionValue rawGuard ![.projection 1] z ![q,payload,r] ![payload] payload'
    intro k
    obtain rfl := Fin.eq_zero k
    exact projectionValue 1 ![q,payload,r]
  have missed : Nonempty (Derivation B Γ (programGraph cell z xs)) := by
    apply compositionValue test ![.projection 0,frameSlot 0 1,.projection 2] z xs ![q,payload,r] rawShape
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases pick (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k))) j
  have call : Nonempty (Derivation B Γ (programGraph (rootCall test) z xs)) :=
    normalizeReject cell xs (zeroNotOne cell xs missed)
  have none : Nonempty (Derivation B Γ (programGraph full (suc z) xs).not) := by
    let H := programGraph full (suc z) xs
    have h : Nonempty (Derivation B (H :: Γ) H) := hyp
    have ok := conjunctionRecover rootTest (rootCall test) xs h
    obtain ⟨bad⟩ := valueUnique (rootCall test) (suc z) z xs (andR ok) (wk call)
    exact ⟨Derivation.implicationIntroduction (sucNeZeroApply bad)⟩
  exact framedReject tag arity ctx ty q w r (conjunctionReject rootTest (rootCall test) xs none)

theorem exact_ExtIsFiveRootRaw : ExtIsFiveRootRaw := by
  intro S K W A C W₀ Q oldRaw
  rfl

theorem exact_ExtErase : ExtErase := by
  intro S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r held
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let slot := guardedChildLeast W₀ L
  let inner := guardedHeadRules cv tv i L slot (K.map encodeTy) Q raw
  let four := fourHeadRaw cv tv i L slot K H Q raw
  let test := compiledStat S K C i W₀ L (statChildPath i cv tv four L) permutation Q
  have head := exact_GuardedHeadRulesOpen cv tv i L slot (K.map encodeTy) Q raw B α Γ ctx ty q w r
  have selection := exact_SelectRawOpen cv tv (compiledSelect i L slot K Q H) inner B α Γ xs
  have statistics := exact_StatRawOpen cv tv test four B α Γ xs
  exact head.1 ((selection.1 (statistics.1 held).1).1)

theorem exact_ExtIntroAwayFromRoots : ExtIntroAwayFromRoots := by
  intro S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r held mark lower select copy stat
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let slot := guardedChildLeast W₀ L
  let inner := guardedHeadRules cv tv i L slot (K.map encodeTy) Q raw
  let four := fourHeadRaw cv tv i L slot K H Q raw
  let test := compiledStat S K C i W₀ L (statChildPath i cv tv four L) permutation Q
  have run := exact_GuardedHeadRulesAwayFromRoots cv tv i L slot (K.map encodeTy) Q raw xs
    held mark lower copy
  have selection := exact_SelectRawOpen cv tv (compiledSelect i L slot K Q H) inner B α Γ xs
  have statistics := exact_StatRawOpen cv tv test four B α Γ xs
  exact statistics.2 (selection.2 run (Or.inl select)) (Or.inl stat)

theorem exact_ExtIntroNonRoot : ExtIntroNonRoot := by
  intro S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r held noRoot
  exact exact_ExtIntroAwayFromRoots S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r held
    (neverRoot 0 1 ctx ty q w r noRoot) (neverRoot 1 0 ctx ty q w r noRoot)
    (neverRoot 2 3 ctx ty q w r noRoot) (neverRoot 3 0 ctx ty q w r noRoot)
    (neverRoot 4 1 ctx ty q w r noRoot)

theorem exact_ExtIntroOtherRoot : ExtIntroOtherRoot := by
  intro S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r tag payload fields large held pick packing
  exact exact_ExtIntroAwayFromRoots S K C cv tv i W₀ L H Q raw B α Γ ctx ty q w r held
    (otherRoot 0 1 tag (by omega) ctx ty q w r payload fields pick packing)
    (otherRoot 1 0 tag (by omega) ctx ty q w r payload fields pick packing)
    (otherRoot 2 3 tag (by omega) ctx ty q w r payload fields pick packing)
    (otherRoot 3 0 tag (by omega) ctx ty q w r payload fields pick packing)
    (otherRoot 4 1 tag (by omega) ctx ty q w r payload fields pick packing)

#print axioms exact_ExtIsFiveRootRaw
#print axioms exact_ExtErase
#print axioms exact_ExtIntroAwayFromRoots
#print axioms exact_ExtIntroNonRoot
#print axioms exact_ExtIntroOtherRoot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
