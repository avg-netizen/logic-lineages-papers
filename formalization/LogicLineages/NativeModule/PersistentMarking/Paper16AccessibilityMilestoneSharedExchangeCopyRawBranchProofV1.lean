module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

/-! Frozen target SHA-256 `0d7d6b50653ab3e2a66fef2f704634a871d2ad0df98310747475f4f22693f217`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRawBranchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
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
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeCopyRootReadTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyPayload transparentCopyCheck)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember physicalCopyRankMask)
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
  (exact_OpenStrictDualSelectedRootLeaf exact_OpenHeadFrontUnderlying)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawView (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (Ann : Program 1) (rawBase base : Program 2) (rawT V T : Program 1) :
    typedStrictDualRaw C s leaf Ann rawBase base rawT V T =
      guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther (typedConstructorFrames Ann))) rawBase base rawT V T) :=
  rfl

private theorem betaView (V : Program 1) (U : Program 2) (leaves : Nat → Program 3) :
    withBetaLeaf V U leaves 3 = leaves 3 := rfl

private theorem leafView (V : Program 1) (leaves : Nat → Program 3) :
    fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves)) 3 =
      branch sourceIsAux (leaves 3) (constantZero 3) := rfl

private theorem maskView (S : Spine.Signature) (K : List Ty) (inner : Nat → Program 3) :
    copyFrontLeaf S K inner 3 = conjunction (inner 3)
      (conjunction physicalCopyCheck (physicalCopyRankMask S K)) := rfl

private theorem branchView (S : Spine.Signature) (K : List Ty) (V : Program 1) (origin : Nat → Program 3) :
    guardedTransparentCopyLeaf S K V origin 3 =
      branch (copyRankSourceMember S K) (origin 3) (conjunction (guard 3 0) (transparentCopyCheck S K V)) := rfl

attribute [local irreducible] typedStrictDualRaw strictDualRaw withBetaLeaf headFrontLeaf
  fAbsClosedFrontLeaf labelFrontLeaf leafAtAuxiliary copyFrontLeaf guardedTransparentCopyLeaf
  physicalCopyRankMask physicalCopyCheck transparentCopyCheck guardedRaw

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

theorem exact_OpenTransparentCopyRawBranch : OpenTransparentCopyRawBranch := by
  intro S K C s Ann V rawT T U rawBase base origin leaves installed B α Γ ctx ty q w r leaf raw envelope accepted
  let xs : Fin 3 → OTerm α := ![q,copyPayload,r]
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  let decorated := fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))
  let inner := guardedTransparentCopyLeaf S K V origin
  let check := transparentCopyCheck S K V
  have ready : G B Γ (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r] := rawView C s leaf Ann rawBase base rawT V T ▸ accepted
  have selected : D B Γ (bit (leaf 3) xs) :=
    exact_OpenStrictDualSelectedRootLeaf C s leaf other rawBase base rawT V T B α Γ
      ctx ty q w r 3 [] (by decide) envelope ready
  have atHead : D B Γ (bit (headFrontLeaf decorated 3) xs) :=
    betaView V U (headFrontLeaf decorated) ▸ selected
  have lower : D B Γ (bit (decorated 3) xs) :=
    exact_OpenHeadFrontUnderlying decorated 3 B α Γ xs (by decide) atHead
  have innerLeaf : D B Γ (bit (branch sourceIsAux (leaves 3) (constantZero 3)) xs) :=
    leafView V leaves ▸ lower
  have rawLeaf := underlying (leaves 3) xs innerLeaf
  have exactShape : D B Γ (bit (conjunction (inner 3)
      (conjunction physicalCopyCheck (physicalCopyRankMask S K))) xs) :=
    (installed.trans (maskView S K inner)) ▸ rawLeaf
  have both := conjunctionRecover (inner 3) (conjunction physicalCopyCheck (physicalCopyRankMask S K))
    xs exactShape
  have masks := conjunctionRecover physicalCopyCheck (physicalCopyRankMask S K) xs
    (both.map Derivation.conjunctionRight)
  refine ⟨masks.map Derivation.conjunctionLeft,?_⟩
  intro member
  have entry : D B Γ (bit (branch (copyRankSourceMember S K) (origin 3)
      (conjunction (guard 3 0) check)) xs) :=
    branchView S K V origin ▸ both.map Derivation.conjunctionLeft
  have active := successorBranchElim (copyRankSourceMember S K) (origin 3) (conjunction (guard 3 0) check)
    (suc z) z xs member entry
  exact (conjunctionRecover (guard 3 0) check xs active).map Derivation.conjunctionRight

#print axioms exact_OpenTransparentCopyRawBranch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyRawBranchProofV1
