module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target7e25bdfea68e3ead244881d4c79a75d1fb7788f47e2346cf28e529f7ee0abed7.
Original PA induction on arbitrary object count, with four quantified codes. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelHeadProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel emb nextTerm varBind)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm congSuc natInduction)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
  (exact_OpenStatWrappedFuelZero exact_OpenStatWrappedFuelStep wrappedFuelBaseWeak wrappedFuelStepWeak)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem baseRow : D B Γ (repeatRow (z : OTerm α)) := by
  apply repeatRowIntro z
  intro β j Δ h H out bound keep
  rw [zRelabel]
  let M := ltF h (suc H) ⊓ (programGraph wrappedFuelLoop out ![z,h] ⊓ programGraph wrappedFuelLoop bound ![z,H])
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have left : D B (M :: Δ) (programGraph wrappedFuelLoop out ![z,h]) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
  have right : D B (M :: Δ) (programGraph wrappedFuelLoop bound ![z,H]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩
  obtain ⟨eOut⟩ := valueUnique wrappedFuelLoop out (rootWitnessTerm (markPayload (suc h))) ![z,h]
    left (exact_OpenStatWrappedFuelZero B β _ h)
  obtain ⟨eBound⟩ := valueUnique wrappedFuelLoop bound (rootWitnessTerm (markPayload (suc H))) ![z,H]
    right (exact_OpenStatWrappedFuelZero B β _ H)
  obtain ⟨codes⟩ := wrappedFuelBaseWeak h H ⟨Derivation.conjunctionLeft data⟩
  exact ⟨Derivation.implicationIntroduction
    (orderRight out (congSuc (symm eBound)) (orderLeft _ (symm eOut) codes))⟩

private theorem successorRow (n : OTerm α) (previous : D B Γ (repeatRow n)) :
    D B Γ (repeatRow (suc n)) := by
  apply repeatRowIntro (suc n)
  intro β j Δ h H out bound keep
  rw [sucRelabel]
  let N := n.relabel j
  let M := ltF h (suc H) ⊓ (programGraph wrappedFuelLoop out ![suc N,h] ⊓
    programGraph wrappedFuelLoop bound ![suc N,H])
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have headBound : D B (M :: Δ) (ltF h (suc H)) := ⟨Derivation.conjunctionLeft data⟩
  have left : D B (M :: Δ) (programGraph wrappedFuelLoop out ![suc N,h]) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
  have right : D B (M :: Δ) (programGraph wrappedFuelLoop bound ![suc N,H]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩
  have row := renameInto previous j Δ keep
  rw [repeatRowRename] at row
  have rowHere := addOne M row
  have result : D B (M :: Δ) (ltF out (suc bound)) := by
    apply programCases wrappedFuelLoop ![N,h] (ltF out (suc bound))
    intro γ k Ω small stay prior
    rw [binaryInputsRename] at prior
    rw [orderRename,sucRelabel]
    have row' := renameInto rowHere k Ω stay
    rw [repeatRowRename] at row'
    have head' := renameInto headBound k Ω stay
    rw [orderRename,sucRelabel] at head'
    have left' := renameInto left k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel] at left'
    have right' := renameInto right k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel] at right'
    apply programCases wrappedFuelLoop ![N.relabel k,H.relabel k] (ltF (out.relabel k) (suc (bound.relabel k)))
    intro δ l Θ large stay' priorLarge
    rw [binaryInputsRename] at priorLarge
    rw [orderRename,sucRelabel]
    let count := (N.relabel k).relabel l
    let a := (h.relabel k).relabel l
    let b := (H.relabel k).relabel l
    let x := (out.relabel k).relabel l
    let y := (bound.relabel k).relabel l
    let p := small.relabel l
    have priorSmall := renameInto prior l Θ stay'
    simp only [programRename,binaryInputsRename] at priorSmall
    have bounded := renameInto head' l Θ stay'
    rw [orderRename,sucRelabel] at bounded
    have actualSmall := renameInto left' l Θ stay'
    simp only [programRename,binaryInputsRename,sucRelabel] at actualSmall
    have actualLarge := renameInto right' l Θ stay'
    simp only [programRename,binaryInputsRename,sucRelabel] at actualLarge
    have earlier := renameInto row' l Θ stay'
    rw [repeatRowRename] at earlier
    obtain ⟨rule⟩ := repeatRowUse count a b p large earlier
    obtain ⟨bounded'⟩ := bounded
    obtain ⟨ps⟩ := priorSmall
    obtain ⟨pl⟩ := priorLarge
    have lower : D B Θ (ltF p (suc large)) :=
      ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction bounded'
        (Derivation.conjunctionIntroduction ps pl))⟩
    obtain ⟨codes⟩ := wrappedFuelStepWeak p large lower
    obtain ⟨eqSmall⟩ := valueUnique wrappedFuelLoop x (lambdaWitnessTerm p) ![suc count,a] actualSmall
      (exact_OpenStatWrappedFuelStep B δ Θ count a p ⟨ps⟩)
    obtain ⟨eqLarge⟩ := valueUnique wrappedFuelLoop y (lambdaWitnessTerm large) ![suc count,b] actualLarge
      (exact_OpenStatWrappedFuelStep B δ Θ count b large ⟨pl⟩)
    exact ⟨orderRight x (congSuc (symm eqLarge)) (orderLeft _ (symm eqSmall) codes)⟩
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem allRows (count : OTerm α) : D B Γ (repeatRow count) := by
  let theta : Formula (α ⊕ Fin 1) := repeatRow (.var (.inr 0))
  have hz : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,repeatRowInstantiate,varBind] using (baseRow (B := B) (Γ := Γ))
  have hs : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have next := successorRow (B := B) (Γ := theta :: Γ.map weaken) (.var (.inr (0 : Fin 1)))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,repeatRowSuccessor,nextTerm,FirstOrder.Language.Term.subst,Sum.elim_inr] using next
  obtain ⟨zero⟩ := hz
  obtain ⟨step⟩ := hs
  have got := Derivation.universalElimination (emb count) (natInduction theta zero step)
  simpa only [theta,repeatRowInstantiate,varBind] using (Nonempty.intro got)

theorem exact_OpenStatWrappedFuelHeadWeak : OpenStatWrappedFuelHeadWeak := by
  intro B α Γ n h H out bound bounded left right
  obtain ⟨rule⟩ := repeatRowUse n h H out bound (allRows n)
  obtain ⟨bounded⟩ := bounded
  obtain ⟨left⟩ := left
  obtain ⟨right⟩ := right
  exact ⟨Derivation.implicationElimination rule
    (Derivation.conjunctionIntroduction bounded (Derivation.conjunctionIntroduction left right))⟩
#print axioms exact_OpenStatWrappedFuelHeadWeak
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelHeadProofV1
