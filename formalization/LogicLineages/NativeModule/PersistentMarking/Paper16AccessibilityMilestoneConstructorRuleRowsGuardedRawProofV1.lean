module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1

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
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft zeroNotOne)
open NumberedWindowInternalSparseRawTick (rootCall rootTest)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
  (exact_ScopedLabelRawOpen exact_ScopedLabelRawAwayFromRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1
  (exact_ScopedRuleRawOpen exact_ScopedRuleRawAway)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw)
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

private theorem neverRoot (tag arity : Nat) (ctx ty q w r : OTerm α)
    (no : Nonempty (Derivation B Γ (programGraph rootTest z ![q,w,r]))) :
    Nonempty (Derivation B Γ (programGraph (rawRootAt tag arity) z ![ctx,ty,q,w,r])) :=
  framedReject tag arity ctx ty q w r (rejectLeft rootTest (rootCall (guard tag arity)) ![q,w,r] no)

private theorem otherRoot (tag arity actual : Nat) (different : actual ≠ tag)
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

theorem exact_GuardedHeadRulesAwayFromRoots (cv tv i : Program 1) (L slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (old : Program 5) (xs : Fin 5 → OTerm α)
    (run : Nonempty (Derivation B Γ (programGraph old (suc z) xs)))
    (mark : Nonempty (Derivation B Γ (programGraph (rawRootAt 0 1) z xs)))
    (lower : Nonempty (Derivation B Γ (programGraph (rawRootAt 1 0) z xs)))
    (copyOff : Nonempty (Derivation B Γ (programGraph (rawRootAt 3 0) z xs))) :
    Nonempty (Derivation B Γ (programGraph (guardedHeadRules cv tv i L slot types Q old) (suc z) xs)) := by
  let copyTest := canonicalCopy i slot types Q
  let inner := scopedRuleRaw cv tv L copyTest 3 0 old
  exact exact_ScopedLabelRawAwayFromRules cv tv i L slot types Q inner B α Γ xs
    (exact_ScopedRuleRawAway cv tv L copyTest 3 0 old B α Γ xs run copyOff) mark lower

theorem exact_GuardedHeadRulesOpen : GuardedHeadRulesOpen := by
  intro cv tv i L slot types Q old B α Γ ctx ty q w r
  dsimp only
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let copyTest := canonicalCopy i slot types Q
  let inner := scopedRuleRaw cv tv L copyTest 3 0 old
  constructor
  · intro run
    have prior := (exact_ScopedLabelRawOpen cv tv i L slot types Q inner B α Γ ctx ty q w r run).1
    exact (exact_ScopedRuleRawOpen cv tv L copyTest 3 0 old B α Γ ctx ty q w r z z prior).1
  let introduce := exact_GuardedHeadRulesAwayFromRoots (B := B) (Γ := Γ) cv tv i L slot types Q old xs
  constructor
  · intro run frame
    exact introduce run (neverRoot 0 1 ctx ty q w r frame) (neverRoot 1 0 ctx ty q w r frame)
      (neverRoot 3 0 ctx ty q w r frame)
  · intro tag payload fields noMark noLower noCopy run pick pack
    exact introduce run (otherRoot 0 1 tag noMark ctx ty q w r payload fields pick pack)
      (otherRoot 1 0 tag noLower ctx ty q w r payload fields pick pack)
      (otherRoot 3 0 tag noCopy ctx ty q w r payload fields pick pack)

#print axioms exact_GuardedHeadRulesAwayFromRoots
#print axioms exact_GuardedHeadRulesOpen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedRawProofV1
