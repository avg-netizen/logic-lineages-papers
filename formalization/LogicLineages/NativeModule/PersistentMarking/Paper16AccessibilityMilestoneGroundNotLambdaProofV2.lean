module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowNumeralGraphChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeValuesThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchWitnessSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof

/-! Proof of the frozen `GroundNotLambdaOnJoinedWindow`
(`Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2`; Fable D, 27 November 2026).

Steps, all inside the calculus:

1. open the carrier (`carrierWindowCases`): address report `(ctx, ty, k)` and the joined window
   report at those fields;
2. the failed neutral test gives raw header 2 (`lambdaHeaderOfNotNeutral`), i.e. the head cell
   of `k` is 2; the ground typing gives `ty = 0` (`openResult`);
3. `k` is a successor: at zero the head cell is the numeral 0 (closed evaluation,
   `exact_NumeralGraph`, with the numeric fact `evaluate cellHead [0] = 0`);
4. at `k = suc prior` the strict half of the joined window is a non-auxiliary row
   (`headerReject 2 6 4`), so it reports the leaf's value `suc ty = suc z`
   (`baseValueAtNonAuxWindow`);
5. the leaf law `NoGroundLambdaLeaf base` refutes that report. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.SourcePresentation ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalControlGraphSupportProof (equalEqn headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
  (numeralNeApply)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne exactPredecessorEvaluation)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowNumeralGraphChecks (exact_NumeralGraph)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeDispatchWitnessSyntaxProof (typedRename)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource rawHeader)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseDecode (leftCandidate)
open NumberedWindowInternalSparseDecodeValuesThinProof (candidates)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (takeUnary unaryRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne headerReject)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2
  (inputsTransport carrierWindowCases joinedWindowHalves baseValueAtNonAuxWindow
    lambdaHeaderOfNotNeutral)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (NoGroundLambdaLeaf)
open Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2

/-- The head-cell selector at the nil code. -/
private theorem headOfZero :
    evaluate cellHead (List.Vector.cons 0 List.Vector.nil) = 0 := by
  change evaluate leftCandidate (List.Vector.ofFn fun _ : Fin 1 =>
    evaluate ID1Completion.InternalEqualityTest.predecessor
      (List.Vector.cons 0 List.Vector.nil)) = 0
  rw [vectorOne]
  change evaluate leftCandidate (List.Vector.cons
    (evaluate ID1Completion.InternalEqualityTest.predecessor
      (List.Vector.cons 0 List.Vector.nil)) List.Vector.nil) = 0
  rw [exactPredecessorEvaluation]
  exact (candidates 0).1.trans (Nat.zero_sub _)

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- At a successor key with lambda head cell, a joined window report at the ground code
contradicts the leaf law. -/
private theorem groundLambdaAbsurd (s : Settings) (base : Program 2) (Tg V tv baseM : Program 1)
    (leafLaw : NoGroundLambdaLeaf base) (ctx prior : OTerm α)
    (window : Nonempty (Derivation body Γ
      (windowAt (joinedAuxiliaryWindow s base Tg V tv baseM) ctx z (suc prior))))
    (head : Nonempty (Derivation body Γ (unary cellHead (numeral 2) (suc prior)))) :
    Nonempty (Derivation body Γ ⊥) := by
  obtain ⟨strict, _, _⟩ := joinedWindowHalves s base Tg V tv baseM ctx z (suc prior) window
  have notAux : Nonempty (Derivation body Γ (unary termShape z (suc prior))) :=
    headerReject 2 6 4 (by decide) (suc prior) head
  have computed : Nonempty (Derivation body Γ (programGraph base (suc z) ![ctx, suc prior])) :=
    baseValueAtNonAuxWindow base Tg ctx prior z notAux strict
  exact leafLaw body α Γ ctx (suc prior) head computed

/-- A joined window report at a key with lambda head cell and ground type code contradicts the
leaf law. -/
private theorem lambdaKeyAbsurd (s : Settings) (base : Program 2) (Tg V tv baseM : Program 1)
    (leafLaw : NoGroundLambdaLeaf base) (ctx ty k : OTerm α)
    (window : Nonempty (Derivation body Γ
      (windowAt (joinedAuxiliaryWindow s base Tg V tv baseM) ctx ty k)))
    (head : Nonempty (Derivation body Γ (unary cellHead (numeral 2) k)))
    (ground : Nonempty (Derivation body Γ (eqn ty z))) :
    Nonempty (Derivation body Γ ⊥) := by
  apply ID1Completion.InternalControlGraphSupportProof.zeroSuccessorCases Γ k ⊥
  · let atNil : Formula α := eqn k z
    have e : Nonempty (Derivation body (atNil :: Γ) (eqn k z)) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have atZero : Nonempty (Derivation body (atNil :: Γ)
        (programGraph cellHead (numeral 2) ![z])) :=
      headTransport cellHead (numeral 2) k z ![] e (addOne atNil head)
    have closed := exact_NumeralGraph 1 cellHead (List.Vector.cons 0 List.Vector.nil) body α
      (atNil :: Γ)
    rw [headOfZero] at closed
    have tape : NumberedWindowNumeralGraphTargets.inputs (List.Vector.cons 0 List.Vector.nil) =
        (![z] : Fin 1 → OTerm α) := by
      funext i
      obtain rfl := Fin.eq_zero i
      rfl
    rw [tape] at closed
    obtain ⟨clash⟩ := valueUnique cellHead (numeral 2) (numeral 0) ![z] atZero closed
    exact ⟨numeralNeApply 2 0 (by decide) clash⟩
  · intro β j Δ prior keep e
    have window' := renameInto window j Δ keep
    have head' := renameInto head j Δ keep
    have ground' := renameInto ground j Δ keep
    rw [windowRename] at window'
    rw [unaryRename, numeralRename] at head'
    rw [eqnRelabel, zRelabel] at ground'
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    have moved : Nonempty (Derivation body Δ (windowAt Q (ctx.relabel j) z (suc prior))) := by
      apply inputsTransport Q (suc z) ![ctx.relabel j, ty.relabel j, k.relabel j]
        ![ctx.relabel j, z, suc prior] _ window'
      intro i
      exact Fin.cases ⟨refl (ctx.relabel j)⟩ (Fin.cases ground' (Fin.cases e
        (fun noIndex => Fin.elim0 noIndex))) i
    have headSucc : Nonempty (Derivation body Δ (unary cellHead (numeral 2) (suc prior))) :=
      headTransport cellHead (numeral 2) (k.relabel j) (suc prior) ![] e head'
    exact groundLambdaAbsurd s base Tg V tv baseM leafLaw (ctx.relabel j) prior moved headSucc

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

theorem exact_GroundNotLambdaOnJoinedWindow : GroundNotLambdaOnJoinedWindow := by
  intro S K W A s base Tg V baseM scalarEq leafLaw c α Γ q held typed notNeutral
  let B := sourceBody A.presentation c
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  apply carrierWindowCases A c Q scalarEq q ⊥ held
  intro β j Δ ctx ty k keep report window _
  have typed' := renameInto typed j Δ keep
  rw [typedRename] at typed'
  have notNeutral' := renameInto notNeutral j Δ keep
  change Nonempty (Derivation B Δ ((atom neutralSource q).relabel j).not) at notNeutral'
  rw [atomRename] at notNeutral'
  obtain ⟨shell⟩ := report
  have shell' : Derivation B Δ (unary addressGood (suc z) (q.relabel j) ⊓
      (unary rawContext ctx (q.relabel j) ⊓ (unary rawResult ty (q.relabel j) ⊓
        unary rawLeast k (q.relabel j)))) := shell
  have good : Nonempty (Derivation B Δ (unary addressGood (suc z) (q.relabel j))) :=
    ⟨Derivation.conjunctionLeft shell'⟩
  have result : Nonempty (Derivation B Δ (programGraph rawResult ty ![q.relabel j])) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight shell'))⟩
  have least : Nonempty (Derivation B Δ (unary rawLeast k (q.relabel j))) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight shell'))⟩
  have header := lambdaHeaderOfNotNeutral (q.relabel j) good notNeutral'
  have keyHead : Nonempty (Derivation B Δ (unary cellHead (numeral 2) k)) :=
    takeUnary cellHead rawLeast (numeral 2) (q.relabel j) k header least
  have requested := openResult A.probes W (formulaType .ground) B β Δ (q.relabel j) ty typed'
    result
  rw [equalEqn] at requested
  have ground : Nonempty (Derivation B Δ (eqn ty z)) := requested
  exact lambdaKeyAbsurd s base Tg V A.typeGuard baseM leafLaw ctx ty k window keyHead ground

#print axioms exact_GroundNotLambdaOnJoinedWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaProofV2
