module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target 342341beb6a7928c5b651ec87548148ee35ef029718676f4fd993bc3064de860. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb nextTerm suc sucRelabel z zRelabel varBind)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc natInduction symm)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1 (entriesBelowRename)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackProofV1 (exact_OpenBoundedRepack)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatZero exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1 (exact_OpenStatWrappedFuelStep)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1 (exact_OpenSparseCellLambdaBound)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1 (exact_OpenWrappedFuelFloor)
open Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem initialRow : D B Γ (repackFuelRow (z : OTerm α)) := by
  apply repackFuelRowIntro z
  intro β j Δ cap out bound keep
  rw [zRelabel]
  let pair := programGraph statRepeat out ![z,cap] ⊓ programGraph wrappedFuelLoop bound ![z,cap]
  have data : Derivation B (pair :: Δ) pair := Derivation.hypothesis List.mem_cons_self
  obtain ⟨outZero⟩ := valueUnique statRepeat out z ![z,cap] ⟨Derivation.conjunctionLeft data⟩
    (exact_OpenStatRepeatZero B β (pair :: Δ) cap)
  exact ⟨Derivation.implicationIntroduction (orderLeft (suc bound) (symm outZero)
    (zeroLessSuccessor bound))⟩

private theorem nextRow (n : OTerm α) (previous : D B Γ (repackFuelRow n)) :
    D B Γ (repackFuelRow (suc n)) := by
  apply repackFuelRowIntro (suc n)
  intro β j Δ cap out bound keep
  rw [sucRelabel]
  let N := n.relabel j
  let pair := programGraph statRepeat out ![suc N,cap] ⊓ programGraph wrappedFuelLoop bound ![suc N,cap]
  have data : Derivation B (pair :: Δ) pair := Derivation.hypothesis List.mem_cons_self
  have left : D B (pair :: Δ) (programGraph statRepeat out ![suc N,cap]) :=
    ⟨Derivation.conjunctionLeft data⟩
  have right : D B (pair :: Δ) (programGraph wrappedFuelLoop bound ![suc N,cap]) :=
    ⟨Derivation.conjunctionRight data⟩
  have row := renameInto previous j Δ keep
  rw [repackFuelRowRename] at row
  have rowHere := addOne pair row
  have result : D B (pair :: Δ) (ltF out (suc bound)) := by
    apply programCases statRepeat ![N,cap] (ltF out (suc bound))
    intro γ k Ω small stay priorSmall
    rw [binaryInputsRename] at priorSmall
    rw [orderRename,sucRelabel]
    apply programCases wrappedFuelLoop ![N.relabel k,cap.relabel k]
      (ltF (out.relabel k) (suc (bound.relabel k)))
    intro δ l Θ large stay' priorLarge
    rw [binaryInputsRename] at priorLarge
    rw [orderRename,sucRelabel]
    let count := (N.relabel k).relabel l
    let C := (cap.relabel k).relabel l
    let x := (out.relabel k).relabel l
    let y := (bound.relabel k).relabel l
    let p := small.relabel l
    have smaller := renameInto priorSmall l Θ stay'
    simp only [programRename,binaryInputsRename] at smaller
    have left' := renameInto (renameInto left k Ω stay) l Θ stay'
    simp only [programRename,binaryInputsRename,sucRelabel] at left'
    have right' := renameInto (renameInto right k Ω stay) l Θ stay'
    simp only [programRename,binaryInputsRename,sucRelabel] at right'
    have earlier := renameInto (renameInto rowHere k Ω stay) l Θ stay'
    simp only [repackFuelRowRename] at earlier
    obtain ⟨rule⟩ := repackFuelRowUse count C p large earlier
    obtain ⟨ps⟩ := smaller
    obtain ⟨pl⟩ := priorLarge
    have old : D B Θ (ltF p (suc large)) :=
      ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction ps pl)⟩
    have capBound := exact_OpenWrappedFuelFloor B δ Θ count C large ⟨pl⟩
    have next := exact_OpenSparseCellLambdaBound B δ Θ C p large capBound old
    obtain ⟨next⟩ := rightSuccessor _ _ next
    obtain ⟨eqSmall⟩ := valueUnique statRepeat x (rawCons C p) ![suc count,C] left'
      (exact_OpenStatRepeatStep B δ Θ count C p ⟨ps⟩)
    obtain ⟨eqLarge⟩ := valueUnique wrappedFuelLoop y (lambdaWitnessTerm large) ![suc count,C] right'
      (exact_OpenStatWrappedFuelStep B δ Θ count C large ⟨pl⟩)
    exact ⟨orderRight x (congSuc (symm eqLarge)) (orderLeft _ (symm eqSmall) next)⟩
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem allRows (count : OTerm α) : D B Γ (repackFuelRow count) := by
  let theta : Formula (α ⊕ Fin 1) := repackFuelRow (.var (.inr 0))
  have zero : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,repackFuelRowInstantiate,varBind] using (initialRow (B := B) (Γ := Γ))
  have step : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have following := nextRow (B := B) (Γ := theta :: Γ.map weaken) (.var (.inr (0 : Fin 1)))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,repackFuelRowSuccessor,nextTerm,Term.subst,Sum.elim_inr] using following
  obtain ⟨base⟩ := zero
  obtain ⟨successor⟩ := step
  have got := Derivation.universalElimination (emb count) (natInduction theta base successor)
  simpa only [theta,repackFuelRowInstantiate,varBind] using (Nonempty.intro got)

theorem exact_OpenContextRepeatFuel : OpenContextRepeatFuel := by
  intro B α Γ count cap out bound first last
  obtain ⟨rule⟩ := repackFuelRowUse count cap out bound (allRows count)
  obtain ⟨first⟩ := first
  obtain ⟨last⟩ := last
  exact ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction first last)⟩

theorem exact_OpenContextRepackFuel : OpenContextRepackFuel := by
  intro B α Γ code count cap raw bound entries counted packed upper
  apply programCases statRepeat ![count,cap] (ltF raw (suc bound))
  intro β j Δ scan keep report
  rw [orderRename,sucRelabel]
  rw [binaryInputsRename] at report
  have e := renameInto entries j Δ keep
  rw [entriesBelowRename] at e
  have c := renameInto counted j Δ keep
  rw [unaryRename] at c
  have p := renameInto packed j Δ keep
  change D B Δ ((unary repack raw code).relabel j) at p
  rw [unaryRename] at p
  have u := renameInto upper j Δ keep
  rw [programRename,binaryInputsRename] at u
  have first := exact_OpenBoundedRepack B β Δ (code.relabel j) (cap.relabel j)
    (count.relabel j) (raw.relabel j) scan e c p report
  have last := exact_OpenContextRepeatFuel B β Δ (count.relabel j) (cap.relabel j) scan
    (bound.relabel j) report u
  exact weakTrans (raw.relabel j) scan (bound.relabel j) first last

#print axioms exact_OpenContextRepeatFuel
#print axioms exact_OpenContextRepackFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelProofV1
