module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof

/-! Frozen target SHA-256 `73eeea5d5023c048a8c2bebd5ea2c090282f8655d2fa2c61584cfb4290ccd4d2`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique compositionValue projectionValue)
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
open Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open SourceComputabilityFormulaSupportProof (numeral)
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
    withBetaLeaf V U leaves 2 = leaves 2 := rfl

private theorem leafView (V : Program 1) (leaves : Nat → Program 3) :
    fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves)) 2 =
      branch sourceIsAux (leaves 2) (constantZero 3) := rfl

private theorem maskView (S : Spine.Signature) (K : List Ty) (Ann : Program 1) (inner : Nat → Program 3) :
    copyFrontLeaf S K (selectFrontLeaf Ann K inner) 2 = conjunction (inner 2)
      (conjunction rawSelectLookupCheck (rawSelectPrefixMask Ann K)) := rfl

attribute [local irreducible] typedStrictDualRaw strictDualRaw withBetaLeaf headFrontLeaf
  fAbsClosedFrontLeaf labelFrontLeaf leafAtAuxiliary copyFrontLeaf selectFrontLeaf guardedRaw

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

theorem exact_OpenSelectTypedRoot : OpenSelectTypedRoot := by
  intro S K C s Ann V rawT T U rawBase base origin inner leaves leaf raw B α Γ ctx ty q w r flag index domains payload xs envelope accepted
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  let decorated := fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))
  have ready : G B Γ (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r] := rawView C s leaf Ann rawBase base rawT V T ▸ accepted
  have selected : D B Γ (bit (leaf 2) xs) :=
    exact_OpenStrictDualSelectedRootLeaf C s leaf other rawBase base rawT V T B α Γ
      ctx ty q w r 2 [flag,index,domains] (by decide) envelope ready
  have atHead : D B Γ (bit (headFrontLeaf decorated 2) xs) :=
    betaView V U (headFrontLeaf decorated) ▸ selected
  have lower : D B Γ (bit (decorated 2) xs) :=
    exact_OpenHeadFrontUnderlying decorated 2 B α Γ xs (by decide) atHead
  have innerLeaf : D B Γ (bit (branch sourceIsAux (leaves 2) (constantZero 3)) xs) := leafView V leaves ▸ lower
  have rawLeaf := underlying (leaves 2) xs innerLeaf
  have exactShape : D B Γ (bit (conjunction (inner 2)
      (conjunction rawSelectLookupCheck (rawSelectPrefixMask Ann K))) xs) :=
    maskView S K Ann inner ▸ rawLeaf
  have both := conjunctionRecover (inner 2) (conjunction rawSelectLookupCheck (rawSelectPrefixMask Ann K))
    xs exactShape
  have masks := conjunctionRecover rawSelectLookupCheck (rawSelectPrefixMask Ann K) xs
    (both.map Derivation.conjunctionRight)
  have good : D B Γ (unary (nodeGood (literal 1 2) 3) (suc z) payload) :=
    (packedNode (literal 1 2) (numeral 2) [flag,index,domains] (literalGraph 2 ![payload])).1
  have exactGuard : D B Γ (bit (guard 2 3) xs) := by
    apply compositionValue (nodeGood (literal 1 2) 3) ![.projection 1] (suc z) xs ![payload] good
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  exact ⟨both.map Derivation.conjunctionLeft,masks.map Derivation.conjunctionLeft,
    masks.map Derivation.conjunctionRight,exactGuard⟩

#print axioms exact_OpenSelectTypedRoot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootReadProofV1
