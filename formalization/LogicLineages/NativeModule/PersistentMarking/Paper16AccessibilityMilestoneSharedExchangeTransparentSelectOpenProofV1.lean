module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 `2621f869dccff218ea705c57bfef865c008554969d6da82a9b925a229e95fe20`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectTypeMember rawSelectPrefixBranches)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem recoverEndpoint (V : Program 1) (n : Fin 3) (xs : Fin 3 → OTerm α)
    (h : D B Γ (bit (onRaw V n) xs)) :
    D B Γ (unary V (suc z) (xs n)) := by
  apply compositionRecover V (fun _ : Fin 1 => .projection n) (suc z) xs ![xs n] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue n xs

private theorem openCheck (V Ann : Program 1) (K : List Ty) (q payload r : OTerm α)
    (h : D B Γ (bit (transparentSelectCheck V Ann K) ![q,payload,r])) :
    TransparentSelectReports V Ann K B Γ q payload r := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have a := conjunctionRecover (onRaw V 0) _ xs h
  have b := conjunctionRecover (onRaw V 2) _ xs (a.map Derivation.conjunctionRight)
  have c := conjunctionRecover rawSelectLookupCheck _ xs (b.map Derivation.conjunctionRight)
  have d := conjunctionRecover rawSelectFlag _ xs (c.map Derivation.conjunctionRight)
  have e := conjunctionRecover (nonzeroBit rawSelectParsed) _ xs (d.map Derivation.conjunctionRight)
  have f := conjunctionRecover (nonzeroBit rawSelectDrop) (rawSelectPrefixBranches Ann (selectRoutes K)) xs
    (e.map Derivation.conjunctionRight)
  exact ⟨recoverEndpoint V 0 xs (a.map Derivation.conjunctionLeft),
    recoverEndpoint V 2 xs (b.map Derivation.conjunctionLeft),c.map Derivation.conjunctionLeft,
    d.map Derivation.conjunctionLeft,e.map Derivation.conjunctionLeft,f.map Derivation.conjunctionLeft,
    f.map Derivation.conjunctionRight⟩

private theorem closeCheck (V Ann : Program 1) (K : List Ty) (q payload r : OTerm α)
    (h : TransparentSelectReports V Ann K B Γ q payload r) :
    D B Γ (bit (transparentSelectCheck V Ann K) ![q,payload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have a := conjunctionAccept (nonzeroBit rawSelectDrop) _ xs h.inside h.route
  have b := conjunctionAccept (nonzeroBit rawSelectParsed) _ xs h.parsed a
  have c := conjunctionAccept rawSelectFlag _ xs h.flag b
  have d := conjunctionAccept rawSelectLookupCheck _ xs h.lookup c
  have e := conjunctionAccept (onRaw V 2) _ xs (onTape V 2 (suc z) xs h.target) d
  exact conjunctionAccept (onRaw V 0) _ xs (onTape V 0 (suc z) xs h.source) e

theorem exact_OpenGuardedTransparentSelect : OpenGuardedTransparentSelect := by
  intro V Ann K old B α Γ q payload r xs real run guardOK ownerOK
  let membership := rawSelectTypeMember Ann K
  let check := transparentSelectCheck V Ann K
  let guarded := branch (guard 2 3) (constantZero 3) (branch membership (old 2) check)
  constructor
  · intro source
    have oldGraph : D B Γ (bit guarded xs) := source
    have reached := successorBranchElim (guard 2 3) (constantZero 3) (branch membership (old 2) check)
      (suc z) z xs guardOK oldGraph
    have positive := successorBranchElim membership (old 2) check (suc z) z xs ownerOK reached
    exact openCheck V Ann K q payload r positive
  · intro h
    have ready := closeCheck V Ann K q payload r h
    have selected := successorBranchIntro membership (old 2) check (suc z) z xs ownerOK ready
    exact successorBranchIntro (guard 2 3) (constantZero 3) (branch membership (old 2) check)
      (suc z) z xs guardOK selected

#print axioms exact_OpenGuardedTransparentSelect

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentSelectOpenProofV1
