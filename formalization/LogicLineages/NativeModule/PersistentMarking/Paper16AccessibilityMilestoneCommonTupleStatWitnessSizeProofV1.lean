module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target7d957d63f18f5a0cdb9eac44bf2baf094cedade59b2b613b96948163dd00205b.
Original list induction bounds the actual constructed witness, retaining its code. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel eqn eqnRelabel emb varBind)
open ID1Completion.InternalTagArithmeticSupportProof (symm congSuc)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1 (exact_OpenDenseConsBounds)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
  (exact_OpenStatWrappedFuelZero exact_OpenStatWrappedFuelStep wrappedFuelStepWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrap statWitnessWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
  (statWitnessWrapRename exact_StatWitnessWrapRows exact_OpenStatWitnessWrapCons)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeSyntaxProofV1
open Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem baseRename {β : Type} (cert cap : OTerm α) (j : α → β) :
    (ltF cert (suc (rootWitnessTerm (markPayload (suc cap))))).relabel j =
      ltF (cert.relabel j) (suc (rootWitnessTerm (markPayload (suc (cap.relabel j))))) := by
  simp only [orderRename,sucRelabel,rootWitnessTerm,markPayload,packedBody,rawConsRename,zRelabel]

private theorem baseRow : D B Γ (sizeRow (z : OTerm α)) := by
  apply sizeRowIntro z
  intro β j Δ cap cert out bound keep
  rw [zRelabel]
  let R := rootWitnessTerm (markPayload (suc cap))
  let M := ltF cert (suc R) ⊓
    (statWitnessWrapGraph out z cert ⊓ programGraph wrappedFuelLoop bound ![z,cap])
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have held : D B (M :: Δ) (statWitnessWrapGraph out z cert) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
  have last : D B (M :: Δ) (programGraph wrappedFuelLoop bound ![z,cap]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩
  obtain ⟨wEq⟩ := valueUnique statWitnessWrap out cert ![z,cert] held
    ((exact_StatWitnessWrapRows B β (M :: Δ)).1 cert)
  obtain ⟨bEq⟩ := valueUnique wrappedFuelLoop bound R ![z,cap] last
    (exact_OpenStatWrappedFuelZero B β _ cap)
  have rel := Derivation.conjunctionLeft data
  exact ⟨Derivation.implicationIntroduction
    (orderRight out (congSuc (symm bEq)) (orderLeft _ (symm wEq) rel))⟩

private theorem consRow (n d t : OTerm α) (cell : D B Γ (consGraph n d t))
    (previous : D B Γ (sizeRow t)) : D B Γ (sizeRow n) := by
  apply sizeRowIntro n
  intro β j Δ cap cert out bound keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have earlier := renameInto previous j Δ keep
  rw [sizeRowRename] at earlier
  let M := ltF cert (suc (rootWitnessTerm (markPayload (suc cap)))) ⊓
    (statWitnessWrapGraph out (n.relabel j) cert ⊓ programGraph wrappedFuelLoop bound ![n.relabel j,cap])
  have data : Derivation B (M :: Δ) M := Derivation.hypothesis List.mem_cons_self
  have smallCert : D B (M :: Δ) (ltF cert (suc (rootWitnessTerm (markPayload (suc cap))))) :=
    ⟨Derivation.conjunctionLeft data⟩
  have held : D B (M :: Δ) (statWitnessWrapGraph out (n.relabel j) cert) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩
  have last : D B (M :: Δ) (programGraph wrappedFuelLoop bound ![n.relabel j,cap]) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight data)⟩
  have result : D B (M :: Δ) (ltF out (suc bound)) := by
    apply exact_OpenStatWitnessWrapCons B β (M :: Δ) (n.relabel j) (d.relabel j) (t.relabel j)
      cert out _ (addOne M c) held
    intro γ k Ω inner stay child outEq
    rw [orderRename,sucRelabel]
    have priorRow := renameInto (addOne M earlier) k Ω stay
    rw [sizeRowRename] at priorRow
    have certBound := renameInto smallCert k Ω stay
    rw [baseRename] at certBound
    have nextCell := renameInto (addOne M c) k Ω stay
    rw [consGraphRename] at nextCell
    have final := renameInto last k Ω stay
    rw [programRename,binaryInputsRename] at final
    apply programCases wrappedFuelLoop ![(t.relabel j).relabel k,cap.relabel k]
      (ltF (out.relabel k) (suc (bound.relabel k)))
    intro δ l Ξ prior stay' loop
    rw [binaryInputsRename] at loop
    rw [orderRename,sucRelabel]
    let n' := ((n.relabel j).relabel k).relabel l
    let d' := ((d.relabel j).relabel k).relabel l
    let t' := ((t.relabel j).relabel k).relabel l
    let cap' := (cap.relabel k).relabel l
    let cert' := (cert.relabel k).relabel l
    let inner' := inner.relabel l
    let out' := (out.relabel k).relabel l
    let bound' := (bound.relabel k).relabel l
    have row' := renameInto priorRow l Ξ stay'
    rw [sizeRowRename] at row'
    have cert'Bound := renameInto certBound l Ξ stay'
    rw [baseRename] at cert'Bound
    have child' := renameInto child l Ξ stay'
    rw [statWitnessWrapRename] at child'
    have cell' := renameInto nextCell l Ξ stay'
    rw [consGraphRename] at cell'
    have final' := renameInto final l Ξ stay'
    rw [programRename,binaryInputsRename] at final'
    have equal := renameInto outEq l Ξ stay'
    simp only [eqnRelabel,lambdaWitnessTerm,packedBody,rawConsRename,numeralRename,zRelabel] at equal
    obtain ⟨rule⟩ := sizeRowUse t' cap' cert' inner' prior row'
    have innerBound : D B Ξ (ltF inner' (suc prior)) :=
      ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction (Classical.choice cert'Bound)
        (Derivation.conjunctionIntroduction (Classical.choice child') (Classical.choice loop)))⟩
    have wrapped := wrappedFuelStepWeak inner' prior innerBound
    obtain ⟨parts⟩ := exact_OpenDenseConsBounds B δ Ξ n' d' t' cell'
    have countBound := successorOrder t' n' ⟨Derivation.conjunctionRight parts⟩
    have bigger := exact_OpenStatWrappedFuelCountWeak B δ Ξ (suc t') n' cap'
      (lambdaWitnessTerm prior) bound' countBound
      (exact_OpenStatWrappedFuelStep B δ Ξ t' cap' prior loop) final'
    obtain ⟨combined⟩ := weakTrans (lambdaWitnessTerm inner') (lambdaWitnessTerm prior) bound' wrapped bigger
    obtain ⟨equal⟩ := equal
    exact ⟨orderLeft _ (symm equal) combined⟩
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private abbrev invariant {α : Type} : Formula (α ⊕ Fin 1) := sizeRow (.var (.inr 0))
private theorem invariantCode (n : OTerm α) : atCode (invariant : Formula (α ⊕ Fin 1)) n = sizeRow n := by
  simp only [atCode,invariant,sizeRowInstantiate,varBind]
private theorem invariantIndex (i : Fin 3) :
    atIndex (invariant : Formula (α ⊕ Fin 1)) i = sizeRow (.var (.inr i)) := by
  unfold atIndex invariant
  rw [sizeRowRename]
  rfl
private theorem constructorsAt : D B Γ (constructors (invariant : Formula (α ⊕ Fin 1))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody invariant)
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n d t
  let R := sizeRow t
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j)) (C.imp ((atIndex invariant 2).imp (atIndex invariant 0)))
  simp only [invariantIndex]
  obtain ⟨done⟩ := consRow (B := B) (Γ := Δ) n d t
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_OpenStatWitnessSize : OpenStatWitnessSize := by
  intro B α Γ binders cap cert out bound small actual loop
  have base : D B Γ (atCode (invariant : Formula (α ⊕ Fin 1)) z) := by
    rw [invariantCode]
    exact baseRow
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := constructorsAt (B := B) (α := α) (Γ := Γ)
  have original : D B Γ (premises (invariant : Formula (α ⊕ Fin 1))) :=
    ⟨Derivation.conjunctionIntroduction base step⟩
  have all := actualOriginalListInductionAtCode B α Γ invariant binders original
  rw [invariantCode] at all
  obtain ⟨use⟩ := sizeRowUse binders cap cert out bound all
  exact ⟨Derivation.implicationElimination use (Derivation.conjunctionIntroduction (Classical.choice small)
    (Derivation.conjunctionIntroduction (Classical.choice actual) (Classical.choice loop)))⟩
#print axioms exact_OpenStatWitnessSize
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeProofV1
