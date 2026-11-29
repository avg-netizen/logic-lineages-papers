module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename makeUnary unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
  (Accepted compareValues either atEndpoint labelSame rankSame baseSame multisetEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
  (constructorHead ordinaryHeader numberedHeader finiteLabelValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
  (compareValueAccepted eitherAcceptLeft eitherAcceptRight)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedContextCompareTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem sameValue (p : Program 1) (x y value : OTerm α)
    (left : D B Γ (unary p value x)) (right : D B Γ (unary p value y)) :
    D B Γ (Accepted (compareValues equalityTest p) y x) :=
  compareValueAccepted equalityTest p value value right left (equalitySelf value)

private theorem both (p q : Program 2) (x y : OTerm α)
    (left : D B Γ (Accepted p y x)) (right : D B Γ (Accepted q y x)) :
    D B Γ (Accepted (conjunction p q) y x) :=
  conjunctionAccept p q ![y,x] left right

theorem exact_OpenContextLabelSame : OpenContextLabelSame := by
  intro B α Γ x y label leftHead rightHead leftLabel rightLabel
  let numberY := atEndpoint numberedHeader 0
  let numberX := atEndpoint numberedHeader 1
  let labels := compareValues equalityTest finiteLabelValue
  have yNumber : D B Γ (Accepted numberY y x) :=
    atEndpointValue numberedHeader 0 ![y,x] (suc z) rightHead
  have xNumber : D B Γ (Accepted numberX y x) :=
    atEndpointValue numberedHeader 1 ![y,x] (suc z) leftHead
  have together := both numberY (conjunction numberX labels) x y yNumber
    (both numberX labels x y xNumber (sameValue finiteLabelValue x y label leftLabel rightLabel))
  exact eitherAcceptRight (conjunction (atEndpoint ordinaryHeader 0) (atEndpoint ordinaryHeader 1))
    (conjunction numberY (conjunction numberX labels)) together

theorem exact_OpenContextComparison : OpenContextComparison := by
  intro d G i types Q bf ef extra baseEq B α Γ x y rank fixedScratch rankX rankY targetHead
    fixedX fixedY label descent
  let head := atEndpoint constructorHead 0
  let cb := canonicalBaseStep d i G types Q bf
  let ce := canonicalExtrasStep d i G types Q ef
  have ranks : D B Γ (Accepted (rankSame Q) y x) := sameValue Q.rank x y rank rankX rankY
  have headReport : D B Γ (Accepted head y x) := atEndpointValue constructorHead 0 ![y,x] (suc z) targetHead
  cases extra with
  | false =>
    let other := scratchSame i G types true
    let empty := scratchEmpty i G types true
    let moving := multisetEarlier d Q.base bf
    have steady : D B Γ (Accepted other y x) :=
      sameValue (scratchBag i G types true) x y fixedScratch fixedX fixedY
    have yes := eitherAcceptLeft other empty steady
    exact eitherAcceptLeft cb ce
      (both (baseStep d Q bf) (conjunction head (either other empty)) x y
        (both (rankSame Q) moving x y ranks descent) (both head (either other empty) x y headReport yes))
  | true =>
    let P := scratchBag i G types false
    have steady : D B Γ (Accepted (scratchSame i G types false) y x) :=
      sameValue P x y fixedScratch fixedX fixedY
    apply programCases repack ![fixedScratch] (Accepted (constructorContextCheck d i G types Q bf ef) y x)
    intro β j Δ box keep packed
    rw [inputsRename] at packed
    let a := x.relabel j
    let b := y.relabel j
    let scratch := fixedScratch.relabel j
    have inX := renameInto fixedX j Δ keep
    have inY := renameInto fixedY j Δ keep
    simp only [unaryRename] at inX inY
    have atX : D B Δ (unary Q.base box a) := by
      rw [baseEq]
      exact makeUnary repack P box a scratch packed inX
    have atY : D B Δ (unary Q.base box b) := by
      rw [baseEq]
      exact makeUnary repack P box b scratch packed inY
    have h := renameInto headReport j Δ keep
    have r := renameInto ranks j Δ keep
    have s := renameInto steady j Δ keep
    have l := renameInto (show D B Γ (Accepted labelSame y x) from label) j Δ keep
    have e := renameInto (show D B Γ (Accepted (multisetEarlier d Q.extras ef) y x) from descent) j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at h r s l e ⊢
    let moving := multisetEarlier d Q.extras ef
    have labelEarlier := both labelSame moving a b l e
    have sameBase : D B Δ (Accepted (baseSame Q) b a) := sameValue Q.base a b box atX atY
    have step := both (rankSame Q) (conjunction (baseSame Q) (conjunction labelSame moving)) a b r
      (both (baseSame Q) (conjunction labelSame moving) a b sameBase labelEarlier)
    have kept := both head (scratchSame i G types false) a b h s
    exact eitherAcceptRight cb ce
      (both (extrasStep d Q ef) (conjunction head (scratchSame i G types false)) a b step kept)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1.exact_OpenContextLabelSame
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1.exact_OpenContextComparison
