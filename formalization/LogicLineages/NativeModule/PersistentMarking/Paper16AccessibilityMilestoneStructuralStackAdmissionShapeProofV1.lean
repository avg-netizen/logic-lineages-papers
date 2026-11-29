module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellFailureProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Positive guards disclose the physical raw header or the genuine sparse cons.
Frozen target SHA-256 `486c97e922a31d416ca2bec2cb825390a37ab5526a66d485640b131666899958`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue successorValue outputTransport valueUnique zeroSuccessorCases)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (withHyp formulaCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel sucRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey unaryAfter binaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalCoverSelectedValidityTargets (layout header headerAt headersAt)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellFailureProof (openFailure)
open NumberedWindowInternalSparseFieldExistentialProof (someConsCases)
open NumberedWindowInternalSparseFieldInductionTargets (someCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelope (applyUnary exactBody nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardArgCons)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (typeAtChild listAtChild)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackNilColumnsProofV1 (exact_OpenNilColumns)
open Paper16AccessibilityMilestoneStructuralStackRawRankReadProofV1 (exact_OpenRawRankRead)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev P (B : Positive (Fin 1)) (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

private theorem validRename {β : Type} (f : Program 1) (x : OTerm α) (j : α → β) :
    (valid f x).relabel j = valid f (x.relabel j) := by
  simp only [valid,programRename,oneRename,sucRelabel,zRelabel]

private theorem orRename {β : Type} (p q : Formula α) (j : α → β) :
    (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl

private theorem headersRename {β : Type} (rows : List (Nat × Nat)) (raw : OTerm α) (j : α → β) :
    (headersAt rows raw).relabel j = headersAt rows (raw.relabel j) := by
  induction rows with
  | nil => simp only [headersAt,eqnRelabel,sucRelabel,zRelabel]
  | cons hd rows ih =>
    obtain ⟨tag,arity⟩ := hd
    simp only [headersAt,orRename,ih,headerAt,unary,programRename,oneRename,sucRelabel,zRelabel]

private theorem moveUnary (p : Program 1) (out x y : OTerm α)
    (same : P B Γ (eqn x y)) (run : G B Γ p out ![x]) : G B Γ p out ![y] := by
  apply inputsTransport p out ![x] ![y] _ run
  intro i
  obtain rfl := Fin.eq_zero i
  exact same

private theorem atKey (prior old : OTerm α) : G B Γ currentKey (suc prior) ![prior,old,z,z] :=
  unaryGraph .succ (.projection 0) (suc prior) prior ![prior,old,z,z] (successorValue ![prior])
    (projectionValue 0 ![prior,old,z,z])

private def route : List (Nat × Nat × Program 4) → Program 4
  | [] => constantZero 4
  | (tag,arity,arm) :: rest => branch (unaryAfter (header tag arity) currentKey) (route rest) arm

private theorem rejected (tag arity : Nat) (raw : OTerm α)
    (denied : P B Γ (headerAt tag arity raw).not) :
    G B Γ (header tag arity) z ![raw] := by
  let q := conjunction (.composition ID1Completion.InternalEqualityTest.equalityTest ![cellHead,literal 1 tag])
    (applyUnary (exactBody arity) cellTail)
  exact conjunctionReject cellGood q ![raw] denied

private theorem routedHeaders (rows : List (Nat × Nat × Program 4)) (raw : OTerm α)
    (xs : Fin 4 → OTerm α) (key : G B Γ currentKey raw xs)
    (selected : G B Γ (route rows) (suc z) xs) :
    P B Γ (headersAt (rows.map (fun r => (r.1,r.2.1))) raw) := by
  induction rows generalizing Γ with
  | nil => exact valueUnique (constantZero 4) (suc z) z xs selected (constantZeroValue xs)
  | cons row rest ih =>
    obtain ⟨tag,arity,arm⟩ := row
    let accept := headerAt tag arity raw
    apply formulaCases accept
    · exact ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
    · have no : G B (accept.not :: Γ) (header tag arity) z ![raw] :=
        rejected tag arity raw ⟨Derivation.hypothesis List.mem_cons_self⟩
      have control := unaryGraph (header tag arity) currentKey z raw xs no (withHyp key _)
      have pass := zeroBranchElim (unaryAfter (header tag arity) currentKey) (route rest) arm
        (suc z) xs control (withHyp selected _)
      exact (ih (withHyp key _) pass).map orRight

private def controls (Ann Ty Head Arrow : Program 1) : List (Nat × Nat × Program 4) :=
  let get (i : Nat) := unaryAfter (NumberedWindowInternalSparsePathEnvelope.field i) currentKey
  let stored (i : Nat) := unaryAfter Ty (get i)
  let head := unaryAfter Head (get 0)
  let term (i : Nat) := typeAtChild (get i)
  let args (i : Nat) := listAtChild (get i)
  let arrow := binaryAfter fieldCons (get 0) (unaryAfter Ann (get 1))
  [(0,2,stored 0),(1,2,stored 0),
    (2,2,conjunction (stored 0) (conjunction (unaryAfter Arrow arrow) (term 1))),
    (3,1,stored 0),(4,2,conjunction head (args 1)),
    (5,5,conjunction head (conjunction (stored 1) (conjunction (args 3) (args 4)))),
    (6,4,conjunction (stored 0) (conjunction (stored 1) (conjunction (term 2) (term 3))))]

theorem exact_GuardHeaders : GuardHeaders := by
  intro Ann Ty Head Arrow B α Γ raw positive
  let T := termGuard Ann Ty Head Arrow
  let f := termGuardStage Ann Ty Head Arrow
  let goal := headersAt layout raw
  apply zeroSuccessorCases Γ raw goal
  · let Δ := eqn raw z :: Γ
    have dead := (exact_OpenNilColumns Ann Ann Ann Ty Head Arrow B α Δ).2.2.1
    have run : G B Δ T (suc z) ![z] := moveUnary T (suc z) raw z
      ⟨Derivation.hypothesis List.mem_cons_self⟩ (withHyp positive _)
    exact (valueUnique T (suc z) z ![z] run dead).map (fun e => .explosion (sucNeZeroApply e))
  · intro β j Δ prior keep same
    have report := renameInto positive j Δ keep
    simp only [validRename] at report
    have unit := moveUnary T (suc z) (raw.relabel j) (suc prior) same report
    apply exact_OpenRawRankRead guardBase f argsGuardStage true B β Δ prior (suc z)
      (goal.relabel j) unit
    intro γ k Ξ old stay table stage
    let p := prior.relabel k
    let n := (raw.relabel j).relabel k
    let xs : Fin 4 → OTerm γ := ![p,old,z,z]
    have same' := renameInto same k Ξ stay
    simp only [eqnRelabel,sucRelabel] at same'
    have key := outputTransport currentKey (suc p) n xs (same'.map symm) (atKey p old)
    simp only [sucRelabel,zRelabel] at stage
    simp only [goal,headersRename]
    exact routedHeaders (controls Ann Ty Head Arrow) n xs key stage

private theorem malformedList (Ann Ty Head Arrow : Program 1) (prior : OTerm α) (goal : Formula α)
    (off : G B Γ cellGood z ![suc prior])
    (positive : P B Γ (valid (argsGuard Ann Ty Head Arrow) (suc prior))) :
    P B Γ goal := by
  let term := termGuardStage Ann Ty Head Arrow
  apply exact_OpenRawRankRead guardBase term argsGuardStage false B α Γ prior (suc z) goal positive
  intro β j Δ old keep table stage
  let p := prior.relabel j
  let raw := suc p
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  let probe := unaryAfter cellGood currentKey
  let run := conjunction (typeAtChild (unaryAfter cellHead currentKey))
    (listAtChild (unaryAfter cellTail currentKey))
  have no := renameInto off j Δ keep
  simp only [programRename,oneRename,sucRelabel,zRelabel] at no
  have branchZero := unaryGraph cellGood currentKey z raw xs no (atKey p old)
  simp only [sucRelabel,zRelabel] at stage
  have bad := zeroBranchElim probe (constantZero 4) run (suc z) xs branchZero stage
  exact (valueUnique (constantZero 4) (suc z) z xs bad (constantZeroValue xs)).map
    (fun e => .explosion (sucNeZeroApply e))

theorem exact_GuardArgumentCases : GuardArgumentCases := by
  intro Ann Ty Head Arrow B α Γ raw goal T A accepted nil con
  apply zeroSuccessorCases Γ raw goal nil
  intro β j Δ prior keep same
  let q := raw.relabel j
  let φ := someCons q
  have report := renameInto accepted j Δ keep
  simp only [validRename] at report
  apply formulaCases φ
  · apply someConsCases q (goal.relabel j) ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k Ξ head tail stay found
    let keepOld (p : Formula β) (prior : p ∈ Δ) : p.relabel k ∈ Ξ :=
      stay p (List.mem_cons_of_mem φ prior)
    have retained := keepsComp Γ Δ Ξ j k keep keepOld
    have accepted := renameInto report k Ξ keepOld
    simp only [validRename] at accepted
    have code := consEquation (q.relabel k) head tail found
    have branch := (exact_GuardArgCons Ann Ty Head Arrow B γ Ξ head tail).mp
      (moveUnary A (suc z) (q.relabel k) (rawCons head tail) code accepted)
    rw [formulaRelabelComposition]
    apply con γ (k ∘ j) Ξ head tail retained
    · simpa only [q,Term.relabel_relabel,rawCons] using code
    · exact branch
  · let Ξ := φ.not :: Δ
    have fail := openFailure B β q
    obtain ⟨paths⟩ := fail
    have denied : P B Ξ (someCons q).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have original : G B Ξ cellGood z ![q] := by
      obtain ⟨denied⟩ := denied
      change P B Ξ (unary cellGood z q)
      exact ⟨Derivation.implicationElimination (weakenClosed (.conjunctionRight paths) Ξ) denied⟩
    have eq : P B Ξ (eqn q (suc prior)) := withHyp same _
    exact malformedList Ann Ty Head Arrow prior (goal.relabel j)
      (moveUnary cellGood z q (suc prior) eq original)
      (moveUnary A (suc z) q (suc prior) eq (withHyp report _))

#print axioms exact_GuardHeaders
#print axioms exact_GuardArgumentCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
