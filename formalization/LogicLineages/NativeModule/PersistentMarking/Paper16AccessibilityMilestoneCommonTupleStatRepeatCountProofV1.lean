module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target01077f0e7c3215805b605304f88efea81c740422cdf543266f6a80416fe43a59. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel emb nextTerm varBind eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm refl addZero addSucc natInduction)
open ID1Completion.InternalAdditionLawsProof (add)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatCountTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatRepeatCountSyntaxProofV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveCount (n m head out : OTerm α) (equal : D B Γ (eqn n m))
    (held : D B Γ (programGraph statRepeat out ![n,head])) :
    D B Γ (programGraph statRepeat out ![m,head]) :=
  inputsTransport statRepeat out ![n,head] ![m,head]
    (fun i => Fin.cases equal (Fin.cases ⟨refl _⟩ (fun noIndex => Fin.elim0 noIndex)) i) held

theorem exact_OpenStatRepeatStrictStep : OpenStatRepeatStrictStep := by
  intro B α Γ n head out next first last
  have built := exact_OpenStatRepeatStep B α Γ n head out first
  obtain ⟨equal⟩ := valueUnique statRepeat next (rawCons head out) ![suc n,head] last built
  obtain ⟨lower⟩ := (exact_OpenRawConsBounds B α Γ head out).2
  exact ⟨orderRight out (symm equal) lower⟩

private theorem baseRow : D B Γ (extendRow (z : OTerm α)) := by
  apply extendRowIntro z
  intro β j Δ n head out bound keep
  rw [zRelabel]
  let M := programGraph statRepeat out ![n,head] ⊓ programGraph statRepeat bound ![add n z,head]
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have left : D B (M :: Δ) (programGraph statRepeat out ![n,head]) := ⟨Derivation.conjunctionLeft data⟩
  have right : D B (M :: Δ) (programGraph statRepeat bound ![add n z,head]) := ⟨Derivation.conjunctionRight data⟩
  have rightAt := moveCount (add n z) n head bound ⟨addZero n⟩ right
  obtain ⟨equal⟩ := valueUnique statRepeat out bound ![n,head] left rightAt
  exact ⟨Derivation.implicationIntroduction (equalToNext equal)⟩

private theorem successorRow (extra : OTerm α) (previous : D B Γ (extendRow extra)) :
    D B Γ (extendRow (suc extra)) := by
  apply extendRowIntro (suc extra)
  intro β j Δ n head out bound keep
  rw [sucRelabel]
  let e := extra.relabel j
  let M := programGraph statRepeat out ![n,head] ⊓ programGraph statRepeat bound ![add n (suc e),head]
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have first : D B (M :: Δ) (programGraph statRepeat out ![n,head]) := ⟨Derivation.conjunctionLeft data⟩
  have last : D B (M :: Δ) (programGraph statRepeat bound ![add n (suc e),head]) := ⟨Derivation.conjunctionRight data⟩
  have row := renameInto previous j Δ keep
  rw [extendRowRename] at row
  have rowHere := addOne M row
  have actualNext := moveCount (add n (suc e)) (suc (add n e)) head bound ⟨addSucc n e⟩ last
  have result : D B (M :: Δ) (ltF out (suc bound)) := by
    apply programCases statRepeat ![add n e,head] (ltF out (suc bound))
    intro γ k Ω prior stay report
    simp only [binaryInputsRename,addRelabel] at report
    rw [orderRename,sucRelabel]
    let n' := n.relabel k
    let e' := e.relabel k
    let h := head.relabel k
    let x := out.relabel k
    let y := bound.relabel k
    have row' := renameInto rowHere k Ω stay
    rw [extendRowRename] at row'
    have start := renameInto first k Ω stay
    rw [programRename,binaryInputsRename] at start
    have finish := renameInto actualNext k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel,addRelabel] at finish
    obtain ⟨use⟩ := extendRowUse e' n' h x prior row'
    obtain ⟨start⟩ := start
    have relation : D B Ω (ltF x (suc prior)) :=
      ⟨Derivation.implicationElimination use
        (Derivation.conjunctionIntroduction start (Classical.choice report))⟩
    have step := exact_OpenStatRepeatStrictStep B γ Ω (add n' e') h prior y report finish
    exact weakTrans x prior y relation (rightSuccessor prior y step)
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem allRows (extra : OTerm α) : D B Γ (extendRow extra) := by
  let theta : Formula (α ⊕ Fin 1) := extendRow (.var (.inr 0))
  have hz : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,extendRowInstantiate,varBind] using (baseRow (B := B) (Γ := Γ))
  have hs : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have next := successorRow (B := B) (Γ := theta :: Γ.map weaken) (.var (.inr (0 : Fin 1)))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,extendRowSuccessor,nextTerm,Term.subst,Sum.elim_inr] using next
  obtain ⟨zero⟩ := hz
  obtain ⟨step⟩ := hs
  have got := Derivation.universalElimination (emb extra) (natInduction theta zero step)
  simpa only [theta,extendRowInstantiate,varBind] using (Nonempty.intro got)

theorem exact_OpenStatRepeatAddWeak : OpenStatRepeatAddWeak := by
  intro B α Γ extra n head out bound first last
  obtain ⟨rule⟩ := extendRowUse extra n head out bound (allRows extra)
  obtain ⟨first⟩ := first
  obtain ⟨last⟩ := last
  exact ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction first last)⟩
#print axioms exact_OpenStatRepeatStrictStep
#print axioms exact_OpenStatRepeatAddWeak
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatCountProofV1
