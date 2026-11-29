module

public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.SourceComputabilityFormulaSupportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Suppliers for visible front tests (Fable D, 27 November 2026; lane "visible programs" of
`lem:arithmetic-accessibility`). No frozen target lives here: these are generic derivation
lemmas over arbitrary programs, used by the front-test proofs of this lane.

* `byCases`, `addOne` — object-level excluded middle and one more hypothesis (the private
  helpers of `Paper16AccessibilityMilestoneTypedRowsProofV2`, made public).
* `nonzeroBranchElim` — a branch whose control provably does not report zero reports its second
  alternative (the missing companion of `zeroBranchElim`/`successorBranchElim`: no successor
  witness for the control is required).
* `tagAccept`, `tagReject` — the literal tag comparison `equalityTest ∘ ![p, literal 1 t]` at a
  reported numeral.
* `headerReject` — a node whose head cell reports the numeral `t` is rejected by every header
  test `header tag arity` with `tag ≠ t`; in particular by `termShape = header 6 4`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases threeTuple)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphProof (conditionalAtNonzero)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport programRename valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary exactBody nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- Case split on an object formula. -/
theorem byCases (test goal : Formula α)
    (yes : Nonempty (Derivation body (test :: Γ) goal))
    (no : Nonempty (Derivation body (test.not :: Γ) goal)) :
    Nonempty (Derivation body Γ goal) := by
  obtain ⟨yes⟩ := yes
  obtain ⟨no⟩ := no
  exact ⟨disjunctionElimination (excludedMiddle test)
    (Derivation.implicationIntroduction yes) (Derivation.implicationIntroduction no)⟩

/-- One more hypothesis. -/
theorem addOne {f : Formula α} (extra : Formula α)
    (h : Nonempty (Derivation body Γ f)) : Nonempty (Derivation body (extra :: Γ) f) :=
  h.map (fun d => addHyp d extra)

/-- A branch whose control does not report zero reports its second alternative. -/
theorem nonzeroBranchElim {n : Nat} (control a b : Program n) (out : OTerm α)
    (xs : Fin n → OTerm α)
    (hc : Nonempty (Derivation body Γ (programGraph control z xs).not))
    (hw : Nonempty (Derivation body Γ (programGraph (branch control a b) out xs))) :
    Nonempty (Derivation body Γ (programGraph b out xs)) := by
  apply programCompositionCases GorbowPRInternalControl.conditional
    (Fin.cons control (Fin.cons a (Fin.cons b Fin.elim0))) out xs _ hw
  intro β j ys Delta hj ht hg
  simp only [programRename]
  have hc' := renameInto hc j Delta hj
  change Nonempty (Derivation body Delta ((programGraph control z xs).relabel j).not) at hc'
  simp only [programRename, zRelabel] at hc'
  obtain ⟨hc'⟩ := hc'
  have hn : Nonempty (Derivation body Delta (eqn (ys 0) z).not) := by
    obtain ⟨reported⟩ := hg 0
    obtain ⟨atZero⟩ := outputTransport control (ys 0) z (fun i => (xs i).relabel j)
      (show Nonempty (Derivation body (eqn (ys 0) z :: Delta) (eqn (ys 0) z)) from
        ⟨Derivation.hypothesis List.mem_cons_self⟩)
      ⟨addHyp reported _⟩
    exact ⟨Derivation.implicationIntroduction
      (Derivation.implicationElimination (addHyp hc' _) atZero)⟩
  have hs := conditionalAtNonzero (ys 0) (ys 1) (ys 2) hn
  rw [threeTuple] at hs
  obtain ⟨heq⟩ := valueUnique GorbowPRInternalControl.conditional (out.relabel j) (ys 2) ys ht hs
  exact outputTransport b (ys 2) (out.relabel j) (fun i => (xs i).relabel j) ⟨symm heq⟩ (hg 2)

/-- The literal tag comparison accepts at the reported numeral. -/
theorem tagAccept (p : Program 1) (t : Nat) (k : OTerm α)
    (tagged : Nonempty (Derivation body Γ (unary p (numeral t) k))) :
    Nonempty (Derivation body Γ
      (unary (.composition equalityTest ![p, literal 1 t]) (suc z) k)) := by
  apply compositionValue equalityTest ![p, literal 1 t] (suc z) ![k] ![numeral t, numeral t]
    (equalitySelf (numeral t))
  intro i
  exact Fin.cases tagged (Fin.cases (literalGraph t ![k]) (fun e => Fin.elim0 e)) i

/-- The literal tag comparison rejects at a different reported numeral. -/
theorem tagReject (p : Program 1) (t tag : Nat) (different : t ≠ tag) (k : OTerm α)
    (tagged : Nonempty (Derivation body Γ (unary p (numeral t) k))) :
    Nonempty (Derivation body Γ
      (unary (.composition equalityTest ![p, literal 1 tag]) z k)) := by
  have unequal : Nonempty (Derivation body Γ (eqn (numeral t : OTerm α) (numeral tag)).not) :=
    ⟨Derivation.implicationIntroduction
      (numeralNeApply t tag different (Derivation.hypothesis List.mem_cons_self))⟩
  apply compositionValue equalityTest ![p, literal 1 tag] z ![k] ![numeral t, numeral tag]
    (equalityReject (numeral t) (numeral tag) unequal)
  intro i
  exact Fin.cases tagged (Fin.cases (literalGraph tag ![k]) (fun e => Fin.elim0 e)) i

/-- A node whose head cell reports the numeral `t` fails every header test for another tag. -/
theorem headerReject (t tag arity : Nat) (different : t ≠ tag) (k : OTerm α)
    (tagged : Nonempty (Derivation body Γ (unary cellHead (numeral t) k))) :
    Nonempty (Derivation body Γ (unary (header tag arity) z k)) := by
  let gate : Program 1 := .composition equalityTest ![cellHead, literal 1 tag]
  let rest : Program 1 := applyUnary (exactBody arity) cellTail
  let inner : Program 1 := conjunction gate rest
  have checked : Nonempty (Derivation body Γ (programGraph gate z ![k])) :=
    tagReject cellHead t tag different k tagged
  have innerZero : Nonempty (Derivation body Γ (programGraph inner z ![k])) :=
    rejectLeft gate rest ![k] checked
  change Nonempty (Derivation body Γ (programGraph (conjunction cellGood inner) z ![k]))
  apply conjunctionReject cellGood inner ![k]
  let accepted : Formula α := programGraph (conjunction cellGood inner) (suc z) ![k]
  obtain ⟨both⟩ := conjunctionRecover (body := body) (Gamma := accepted :: Γ) cellGood inner ![k]
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨innerZero⟩ := innerZero
  obtain ⟨clash⟩ := valueUnique inner (suc z) z ![k]
    ⟨Derivation.conjunctionRight both⟩ ⟨addHyp innerZero accepted⟩
  exact ⟨Derivation.implicationIntroduction (sucNeZeroApply clash)⟩

#print axioms nonzeroBranchElim
#print axioms tagAccept
#print axioms tagReject
#print axioms headerReject

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
