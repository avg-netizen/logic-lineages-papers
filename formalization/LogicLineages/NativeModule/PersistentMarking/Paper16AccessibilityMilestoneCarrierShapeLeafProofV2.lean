module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxNumericProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedMemoZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSharedMemoRowCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Proofs of the frozen leaf-level statements of
`Paper16AccessibilityMilestoneCarrierShapeTargetsV2` (Fable D, 28 November 2026):
`ShapeFrontSyntaxCalibrated`, `OpenShapeFrontSyntax`, `UnitAuxSyntaxHeaders`; and the two
suppliers `headersIntro`, `headersCases` for the object disjunction `headersAt`.

* Calibration: composition of Fable B2's `exact_VariableFrontSyntaxCalibrated` with the legacy
  `exact_CoverSelectedValidityCalibration`.
* Front leaf: case split on the header test `header 0 2`; accepted — first disjunct; not
  accepted — the header reports zero (`conjunctionReject`), the branch returns
  `selectedValidity V₀`, whose acceptance lists a header (`exact_OpenCoverSelectedValidityHeaders`).
* Installed syntax `unitAuxSyntax V TV = normalize (auxSyntax V TV)`: case split on the
  auxiliary shape `termShape = header 6 4`; accepted — last disjunct; rejected — the memo row of
  a successor key is the leaf's value (`exact_OpenCoverSharedMemoRowCases`, `certain` rejects
  with its shape conjunct), and the key zero is never accepted
  (`exact_OpenCoverSelectedMemoZero`). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof
  (headTransport projectionValue successorValue valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter currentKey)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalAuxMeasureStepTargets (shapeCheck certain earlierAt)
open NumberedWindowInternalCoverAuxSyntaxTargets (auxSyntax auxSyntaxUpdate auxAccept)
open NumberedWindowInternalCoverSelectedMemoZeroProof (exact_OpenCoverSelectedMemoZero)
open NumberedWindowInternalCoverSelectedValidityNumericProof (exact_CoverSelectedValidityCalibration)
open NumberedWindowInternalCoverSelectedValidityOpenProof (exact_OpenCoverSelectedValidityHeaders)
open NumberedWindowInternalCoverSelectedValidityTargets
  (header headerAt headersAt layout selectedValidity)
open NumberedWindowInternalCoverSharedMemoRowCasesProof (exact_OpenCoverSharedMemoRowCases)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax variableCheck)
open Paper16AccessibilityMilestoneVariableFrontSyntaxNumericProofV2
  (exact_VariableFrontSyntaxCalibrated)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2

theorem exact_ShapeFrontSyntaxCalibrated : ShapeFrontSyntaxCalibrated := by
  intro TV V₀ typeFit calibrated
  exact exact_VariableFrontSyntaxCalibrated TV (selectedValidity V₀) typeFit
    (exact_CoverSelectedValidityCalibration V₀ calibrated)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- A listed header report enters the object disjunction. -/
theorem headersIntro (xs : List (Nat × Nat)) (tag arity : Nat) (listed : (tag, arity) ∈ xs)
    (k : OTerm α) (held : Nonempty (Derivation body Γ (headerAt tag arity k))) :
    Nonempty (Derivation body Γ (headersAt xs k)) := by
  induction xs with
  | nil => cases listed
  | cons part rest ih =>
    obtain ⟨t, a⟩ := part
    rcases List.mem_cons.mp listed with same | later
    · obtain ⟨d⟩ := held
      cases same
      exact ⟨orLeft d⟩
    · obtain ⟨d⟩ := ih later
      exact ⟨orRight d⟩

/-- Elimination of the object disjunction of headers. -/
theorem headersCases (xs : List (Nat × Nat)) (k : OTerm α) (goal : Formula α)
    (held : Nonempty (Derivation body Γ (headersAt xs k)))
    (branches : ∀ tag arity : Nat, (tag, arity) ∈ xs →
      Nonempty (Derivation body (headerAt tag arity k :: Γ) goal)) :
    Nonempty (Derivation body Γ goal) := by
  induction xs generalizing Γ with
  | nil =>
    obtain ⟨impossible⟩ := held
    have bad : Derivation body Γ (eqn (suc z) z) := impossible
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  | cons part rest ih =>
    obtain ⟨tag, arity⟩ := part
    obtain ⟨split⟩ := held
    have split' : Derivation body Γ (headerAt tag arity k ⊔ headersAt rest k) := split
    obtain ⟨first⟩ := branches tag arity List.mem_cons_self
    let R := headersAt rest k
    have later : Nonempty (Derivation body (R :: Γ) goal) := by
      apply ih (Γ := R :: Γ) ⟨Derivation.hypothesis List.mem_cons_self⟩
      intro tag' arity' listed
      obtain ⟨b⟩ := branches tag' arity' (List.mem_cons_of_mem _ listed)
      exact ⟨Derivation.weakening (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | old
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)) b⟩
    obtain ⟨later⟩ := later
    exact ⟨disjunctionElimination split' (Derivation.implicationIntroduction first)
      (Derivation.implicationIntroduction later)⟩

/-- A header test that is not accepted reports zero. -/
theorem headerRejectOfNot (tag arity : Nat) (k : OTerm α)
    (refused : Nonempty (Derivation body Γ (unary (header tag arity) (suc z) k).not)) :
    Nonempty (Derivation body Γ (unary (header tag arity) z k)) := by
  unfold header nodeGood at refused ⊢
  exact conjunctionReject cellGood _ ![k] refused

private theorem variableListed : ((0, 2) : Nat × Nat) ∈ layout := by simp [layout]

private theorem auxiliaryListed : ((6, 4) : Nat × Nat) ∈ layout := by simp [layout]

theorem exact_OpenShapeFrontSyntax : OpenShapeFrontSyntax := by
  intro TV V₀ body α Γ k held
  let test : Formula α := unary (header 0 2) (suc z) k
  have held' : Nonempty (Derivation body Γ
      (programGraph (branch (header 0 2) (selectedValidity V₀) (variableCheck TV)) (suc z)
        ![k])) := held
  apply byCases test
  · exact headersIntro layout 0 2 variableListed k ⟨Derivation.hypothesis List.mem_cons_self⟩
  · have rejected : Nonempty (Derivation body (test.not :: Γ)
        (programGraph (header 0 2) z ![k])) :=
      headerRejectOfNot 0 2 k ⟨Derivation.hypothesis List.mem_cons_self⟩
    have inner : Nonempty (Derivation body (test.not :: Γ)
        (unary (selectedValidity V₀) (suc z) k)) :=
      zeroBranchElim (header 0 2) (selectedValidity V₀) (variableCheck TV) (suc z) ![k]
        rejected (addOne test.not held')
    obtain ⟨both⟩ := exact_OpenCoverSelectedValidityHeaders V₀ body α (test.not :: Γ) k inner
    exact ⟨Derivation.conjunctionRight both⟩

/-- At a non-auxiliary successor key the selected syntax memo reports its leaf. -/
private theorem auxSyntaxAtSuccessor (V T : Program 1) (prior : OTerm α)
    (notAux : Nonempty (Derivation body Γ (unary termShape z (suc prior))))
    (accepted : Nonempty (Derivation body Γ (unary (auxSyntax V T) (suc z) (suc prior)))) :
    Nonempty (Derivation body Γ (unary V (suc z) (suc prior))) := by
  apply exact_OpenCoverSharedMemoRowCases (auxSyntaxUpdate V T) body α Γ prior (suc z) _ accepted
  intro β j Δ old keep row
  simp only [unaryRename, sucRelabel, zRelabel]
  have notAux' := renameInto notAux j Δ keep
  simp only [unaryRename, zRelabel, sucRelabel] at notAux'
  let p := prior.relabel j
  let tape : Fin 4 → OTerm β := ![p, old, z, z]
  have key : Nonempty (Derivation body Δ (programGraph currentKey (suc p) tape)) :=
    unaryGraph .succ (.projection 0) (suc p) p tape (successorValue ![p]) (projectionValue 0 tape)
  have noShape : Nonempty (Derivation body Δ (programGraph shapeCheck z tape)) :=
    unaryGraph termShape currentKey z (suc p) tape notAux' key
  have off : Nonempty (Derivation body Δ (programGraph certain z tape)) :=
    rejectLeft shapeCheck (conjunction (earlierAt 2) (earlierAt 3)) tape noShape
  have update := row.update
  simp only [sucRelabel, zRelabel] at update
  have leafCall : Nonempty (Derivation body Δ
      (programGraph (unaryAfter V currentKey) (suc z) tape)) :=
    zeroBranchElim certain (unaryAfter V currentKey) (auxAccept T) (suc z) tape off update
  apply compositionRecover V (fun _ : Fin 1 => currentKey) (suc z) tape ![suc p] leafCall
  intro i
  obtain rfl := Fin.eq_zero i
  exact key

/-- At a non-auxiliary key the selected syntax memo reports its leaf. -/
theorem auxSyntaxNonAuxLeaf (V T : Program 1) (k : OTerm α)
    (notAux : Nonempty (Derivation body Γ (unary termShape z k)))
    (accepted : Nonempty (Derivation body Γ (unary (auxSyntax V T) (suc z) k))) :
    Nonempty (Derivation body Γ (unary V (suc z) k)) := by
  apply zeroSuccessorCases Γ k _
  · let atNil : Formula α := eqn k z
    have e : Nonempty (Derivation body (atNil :: Γ) (eqn k z)) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have atZero : Nonempty (Derivation body (atNil :: Γ)
        (programGraph (auxSyntax V T) (suc z) ![z])) :=
      headTransport (auxSyntax V T) (suc z) k z ![] e (addOne atNil accepted)
    have initial : Nonempty (Derivation body (atNil :: Γ)
        (programGraph (auxSyntax V T) z ![z])) :=
      exact_OpenCoverSelectedMemoZero (auxSyntaxUpdate V T) body α (atNil :: Γ)
    obtain ⟨clash⟩ := valueUnique (auxSyntax V T) (suc z) z ![z] atZero initial
    exact ⟨Derivation.explosion (sucNeZeroApply clash)⟩
  · intro β j Δ prior keep e
    rw [unaryRename, sucRelabel, zRelabel]
    have notAux' := renameInto notAux j Δ keep
    have accepted' := renameInto accepted j Δ keep
    simp only [unaryRename, zRelabel, sucRelabel] at notAux' accepted'
    have notAuxS : Nonempty (Derivation body Δ (unary termShape z (suc prior))) :=
      headTransport termShape z (k.relabel j) (suc prior) ![] e notAux'
    have acceptedS : Nonempty (Derivation body Δ (unary (auxSyntax V T) (suc z) (suc prior))) :=
      headTransport (auxSyntax V T) (suc z) (k.relabel j) (suc prior) ![] e accepted'
    have leaf := auxSyntaxAtSuccessor V T prior notAuxS acceptedS
    obtain ⟨e⟩ := e
    exact headTransport V (suc z) (suc prior) (k.relabel j) ![] ⟨symm e⟩ leaf

theorem exact_UnitAuxSyntaxHeaders : UnitAuxSyntaxHeaders := by
  intro V TV leafLaw body α Γ k held
  have inner : Nonempty (Derivation body Γ (unary (auxSyntax V TV) (suc z) k)) :=
    normalizeRecover (auxSyntax V TV) ![k] held
  let test : Formula α := unary (header 6 4) (suc z) k
  apply byCases test
  · exact headersIntro layout 6 4 auxiliaryListed k ⟨Derivation.hypothesis List.mem_cons_self⟩
  · have notAux : Nonempty (Derivation body (test.not :: Γ) (unary termShape z k)) :=
      headerRejectOfNot 6 4 k ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact leafLaw body α (test.not :: Γ) k
      (auxSyntaxNonAuxLeaf V TV k notAux (addOne test.not inner))

#print axioms exact_ShapeFrontSyntaxCalibrated
#print axioms exact_OpenShapeFrontSyntax
#print axioms exact_UnitAuxSyntaxHeaders
#print axioms headersIntro
#print axioms headersCases
#print axioms auxSyntaxNonAuxLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
