module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! The finite-label and ω elimination rows for the frozen comparison AST,
SHA-256 a7f92ae4adc8d17a21004817e4bd7d67aa49e3d078c5d25d604b7020e98b7f57. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (rankIsRename baseOfRename labelSucRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR mp impI hyp wk exfalso)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2 (renamed)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

attribute [local irreducible] programGraph

section Arithmetic

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem acceptedRename {β : Type} (p : Program 2) (a b : OTerm α) (j : α → β) :
    (Accepted p a b).relabel j = Accepted p (a.relabel j) (b.relabel j) := by
  simp only [Accepted, programRename, sucRelabel, zRelabel, binaryInputsRename]

private theorem readLabels (cmp : Program 2) (x' x : OTerm α) (goal : Formula α)
    (held : Nonempty (Derivation body Γ (Accepted (compareValues cmp finiteLabelValue) x' x)))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u v : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation body Δ (unary finiteLabelValue u (x'.relabel j))) →
      Nonempty (Derivation body Δ (unary finiteLabelValue v (x.relabel j))) →
      Nonempty (Derivation body Δ (Accepted cmp u v)) →
      Nonempty (Derivation body Δ (goal.relabel j))) :
    Nonempty (Derivation body Γ goal) := by
  let ps : Fin 2 → Program 2 := ![atEndpoint finiteLabelValue 0, atEndpoint finiteLabelValue 1]
  apply programCompositionCases cmp ps (suc z) ![x',x] goal held
  intro β j ys Δ keep compared report
  have left := report 0
  have right := report 1
  simp only [binaryInputsRename] at left right
  have eq : ys = ![ys 0, ys 1] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  rw [sucRelabel, zRelabel, eq] at compared
  exact use β j Δ (ys 0) (ys 1) keep
    (atEndpointRecover finiteLabelValue 0 ![x'.relabel j, x.relabel j] (ys 0) left)
    (atEndpointRecover finiteLabelValue 1 ![x'.relabel j, x.relabel j] (ys 1) right) compared

private theorem numberedFromEarlier (x' x : OTerm α)
    (accepted : Nonempty (Derivation body Γ (Accepted labelEarlier x' x))) :
    Nonempty (Derivation body Γ (atom numberedHeader x')) := by
  have paired := conjunctReport (atEndpoint numberedHeader 0)
    (either (atEndpoint ordinaryHeader 1)
      (conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue))) x' x accepted
  exact atEndpointRecover numberedHeader 0 ![x', x] (suc z) (andL paired)

private theorem earlierFinite (n x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelEarlier x' x)))
    (bounded : Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x))) :
    Nonempty (Derivation body Γ (Accepted constructorLabel n x')) := by
  let branch := conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
  have paired := conjunctReport (atEndpoint numberedHeader 0)
    (either (atEndpoint ordinaryHeader 1) branch) x' x held
  have small := numberedFromEarlier x' x held
  apply stationaryCases (eitherReport (atEndpoint ordinaryHeader 1) branch x' x (andR paired))
  · have ord : Nonempty (Derivation body (Accepted (atEndpoint ordinaryHeader 1) x' x :: Γ)
        (atom ordinaryHeader x)) := atEndpointRecover ordinaryHeader 1 ![x', x] (suc z) hyp
    exact exfalso (noOrdinaryFiniteLabel (suc n) x ord (wk bounded))
  · have read := conjunctReport (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
      x' x (show Nonempty (Derivation body (Accepted branch x' x :: Γ) (Accepted branch x' x)) from hyp)
    have finite : Nonempty (Derivation body (Accepted branch x' x :: Γ) (atom numberedHeader x)) :=
      atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL read)
    apply readLabels ltTest x' x (Accepted constructorLabel n x') (andR read)
    intro β j Δ u v keep child source comparison
    rw [acceptedRename]
    have finite' := renamed finite j Δ keep (atomRename _ _ _)
    have small' := renamed (wk small) j Δ keep (atomRename _ _ _)
    have bound' := renamed (wk bounded) j Δ keep (by rw [acceptedRename, sucRelabel])
    have upper := strictFromLabel (suc (n.relabel j)) (x.relabel j) v finite' source bound'
    exact labelFromStrict (n.relabel j) (x'.relabel j) u small' child
      (strictWeakTrans u v (n.relabel j) (lessOfAcceptance u v comparison) upper)

private theorem equalFinite (n x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelSame x' x)))
    (bounded : Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x))) :
    Nonempty (Derivation body Γ (Accepted constructorLabel (suc n) x')) := by
  let o := conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1)
  let f := conjunction (atEndpoint numberedHeader 0)
    (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue))
  apply stationaryCases (eitherReport o f x' x held)
  · have read := conjunctReport (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1) x' x
      (show Nonempty (Derivation body (Accepted o x' x :: Γ) (Accepted o x' x)) from hyp)
    have ord := atEndpointRecover ordinaryHeader 1 ![x',x] (suc z) (andR read)
    exact exfalso (noOrdinaryFiniteLabel (suc n) x ord (wk bounded))
  · have read := conjunctReport (atEndpoint numberedHeader 0)
      (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)) x' x
      (show Nonempty (Derivation body (Accepted f x' x :: Γ) (Accepted f x' x)) from hyp)
    have more := conjunctReport (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)
      x' x (andR read)
    have child := atEndpointRecover numberedHeader 0 ![x',x] (suc z) (andL read)
    have source := atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL more)
    apply programCases finiteLabelValue ![x] (Accepted constructorLabel (suc n) x')
    intro β j Δ v keep h
    rw [inputsRename] at h
    rw [acceptedRename, sucRelabel]
    have byEquality := renamed (andR more) j Δ keep (acceptedRename _ _ _ _)
    have v' := sameCoordinate finiteLabelValue (x'.relabel j) (x.relabel j) v byEquality h
    have finite' := renamed source j Δ keep (atomRename _ _ _)
    have finiteChild := renamed child j Δ keep (atomRename _ _ _)
    have bound' := renamed (wk bounded) j Δ keep (by rw [acceptedRename, sucRelabel])
    exact labelFromStrict (suc (n.relabel j)) (x'.relabel j) v finiteChild v'
      (strictFromLabel (suc (n.relabel j)) (x.relabel j) v finite' h bound')

private theorem equalOmega (x' x : OTerm α)
    (held : Nonempty (Derivation body Γ (Accepted labelSame x' x)))
    (ordinary : Nonempty (Derivation body Γ (atom ordinaryHeader x))) :
    Nonempty (Derivation body Γ (atom ordinaryHeader x')) := by
  let o := conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1)
  let f := conjunction (atEndpoint numberedHeader 0)
    (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue))
  apply stationaryCases (eitherReport o f x' x held)
  · have read := conjunctReport (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1) x' x
      (show Nonempty (Derivation body (Accepted o x' x :: Γ) (Accepted o x' x)) from hyp)
    exact atEndpointRecover ordinaryHeader 0 ![x', x] (suc z) (andL read)
  · have read := conjunctReport (atEndpoint numberedHeader 0)
      (conjunction (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)) x' x
      (show Nonempty (Derivation body (Accepted f x' x :: Γ) (Accepted f x' x)) from hyp)
    have more := conjunctReport (atEndpoint numberedHeader 1) (compareValues equalityTest finiteLabelValue)
      x' x (andR read)
    have yes := atEndpointRecover numberedHeader 1 ![x',x] (suc z) (andL more)
    have no := ordinaryRejectsNumbered x (wk ordinary)
    obtain ⟨bad⟩ := valueUnique numberedHeader (suc z) z ![x] yes no
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

end Arithmetic
