module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

/-! Frozen target SHA-256 `a7344f0e7fa24544a85452b143d3f9c42c3452a28986b85053dd5fd3dd501b4b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf markChecks lowerChecks)
open Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
  (exact_OpenStrictDualSelectedRootLeaf exact_OpenHeadFrontUnderlying)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawView (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1) :
    typedStrictDualRaw C s leaf Ann rawBase base rawT V T =
      guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther (typedConstructorFrames Ann))) rawBase base rawT V T) :=
  rfl

private theorem betaZero (V : Program 1) (U : Program 2) (p : Nat → Program 3) :
    withBetaLeaf V U p 0 = p 0 := rfl

private theorem betaOne (V : Program 1) (U : Program 2) (p : Nat → Program 3) :
    withBetaLeaf V U p 1 = p 1 := rfl

private theorem frontZero (V : Program 1) (p : Nat → Program 3) :
    fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary p)) 0 =
      conjunction (branch sourceIsAux (p 0) (constantZero 3)) markChecks := rfl

private theorem frontOne (V : Program 1) (p : Nat → Program 3) :
    fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary p)) 1 =
      conjunction (branch sourceIsAux (p 1) (constantZero 3)) lowerChecks := rfl

private theorem markFront (p : Nat → Program 3) :
    labelFrontLeaf p 0 = conjunction (p 0) markChecks := rfl

private theorem lowerFront (p : Nat → Program 3) :
    labelFrontLeaf p 1 = conjunction (p 1) lowerChecks := rfl

attribute [local irreducible] typedStrictDualRaw strictDualRaw withBetaLeaf headFrontLeaf
  fAbsClosedFrontLeaf labelFrontLeaf leafAtAuxiliary guardedRaw

private theorem underlying (p : Program 3) (xs : Fin 3 → OTerm α)
    (seen : D B Γ (bit (branch sourceIsAux p (constantZero 3)) xs)) :
    D B Γ (bit p xs) := by
  apply optionGraphCases sourceIsAux xs (bit p xs)
  · intro β j Δ keep zero
    have held := renameInto seen j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at held ⊢
    exact zeroBranchElim sourceIsAux p (constantZero 3) (suc z) _ zero held
  · intro β j Δ k keep found
    have held := renameInto seen j Δ keep
    simp only [bit,programRename,sucRelabel,zRelabel] at held ⊢
    let xs' : Fin 3 → OTerm β := fun i => (xs i).relabel j
    have impossible := successorBranchElim sourceIsAux p (constantZero 3) (suc z) k xs' found held
    exact (valueUnique (constantZero 3) (suc z) z xs' impossible (constantZeroValue xs')).map
      (fun e => Derivation.explosion (sucNeZeroApply e))

private theorem extractLabel (leaf mask : Program 3) (xs : Fin 3 → OTerm α)
    (seen : D B Γ (bit (conjunction (branch sourceIsAux leaf (constantZero 3)) mask) xs)) :
    D B Γ (bit (conjunction leaf mask) xs) := by
  have both := conjunctionRecover (branch sourceIsAux leaf (constantZero 3)) mask xs seen
  exact conjunctionAccept leaf mask xs (underlying leaf xs (both.map Derivation.conjunctionLeft))
    (both.map Derivation.conjunctionRight)

theorem exact_OpenForwardLabelRawBranches : OpenForwardLabelRawBranches := by
  intro C s Ann V rawT T U rawBase base leaves B α Γ ctx ty q w r stamp leaf raw accepted
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  let decorated := fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))
  have ready : G B Γ (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r] := rawView C s leaf Ann rawBase base rawT V T ▸ accepted
  constructor
  · intro envelope
    let xs : Fin 3 → OTerm α := ![q,markPayload stamp,r]
    have selected : D B Γ (bit (leaf 0) xs) :=
      exact_OpenStrictDualSelectedRootLeaf C s leaf other rawBase base rawT V T B α Γ
        ctx ty q w r 0 [stamp] (by decide) envelope ready
    have head : D B Γ (bit (headFrontLeaf decorated 0) xs) :=
      betaZero V U (headFrontLeaf decorated) ▸ selected
    have opened : D B Γ (bit (decorated 0) xs) :=
      exact_OpenHeadFrontUnderlying decorated 0 B α Γ xs (by decide) head
    have branchSeen : D B Γ (bit
        (conjunction (branch sourceIsAux (leaves 0) (constantZero 3)) markChecks) xs) := by
      change D B Γ (bit (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves)) 0) xs) at opened
      rw [frontZero V leaves] at opened
      exact opened
    have bits := extractLabel (leaves 0) markChecks xs branchSeen
    exact (markFront leaves).symm ▸ bits
  · intro envelope
    let xs : Fin 3 → OTerm α := ![q,lowerPayload,r]
    have selected : D B Γ (bit (leaf 1) xs) :=
      exact_OpenStrictDualSelectedRootLeaf C s leaf other rawBase base rawT V T B α Γ
        ctx ty q w r 1 [] (by decide) envelope ready
    have head : D B Γ (bit (headFrontLeaf decorated 1) xs) :=
      betaOne V U (headFrontLeaf decorated) ▸ selected
    have opened : D B Γ (bit (decorated 1) xs) :=
      exact_OpenHeadFrontUnderlying decorated 1 B α Γ xs (by decide) head
    have branchSeen : D B Γ (bit
        (conjunction (branch sourceIsAux (leaves 1) (constantZero 3)) lowerChecks) xs) := by
      change D B Γ (bit (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves)) 1) xs) at opened
      rw [frontOne V leaves] at opened
      exact opened
    have bits := extractLabel (leaves 1) lowerChecks xs branchSeen
    exact (lowerFront leaves).symm ▸ bits

#print axioms exact_OpenForwardLabelRawBranches

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1
