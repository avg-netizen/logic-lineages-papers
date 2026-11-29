module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendTransitionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Frozen d8a8fdc34eba9f059f74aab8a3e9b7bf03734e8a30db47fdb608b897034a1f42.
The original unit-weight dense fold counts each physical cell exactly once. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthFoldProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding liftBind varBind suc z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalApplicationValidityStackAppendTransitionProof (pairZero)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (pairLeft)
open ID1Completion.InternalUnpair (left)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthSyntaxProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1 (exact_DenseArgumentFoldNil)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1 (exact_DenseArgumentFoldConsRecover)
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev invariant {α : Type} : Formula (α ⊕ Fin 1) := lengthRow (.var (.inr 0))
private theorem invariantCode {α : Type} (code : OTerm α) :
    atCode (invariant (α := α)) code = lengthRow code := by
  rw [atCode,instantiate,bindEmbedding]
  change (lengthRow (FirstOrder.Language.Term.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))).subst _ = _
  rw [lengthRowSubst]
  simp only [varBind]
private theorem invariantIndex {α : Type} (i : Fin 3) :
    atIndex (invariant (α := α)) i = lengthRow (.var (.inr i)) := by
  unfold atIndex
  change (lengthRow (FirstOrder.Language.Term.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))).relabel _ = _
  rw [lengthRowRename]
  rfl

private theorem baseRow : D B Γ (lengthRow z) := by
  apply lengthRowIntro z
  intro β j Δ count folded keep
  rw [zRelabel]
  let H := unary poolLength count z ⊓ unary unitFold folded z
  have result : D B (H :: Δ) (unary left count folded) := by
    have countRun : D B (H :: Δ) (unary poolLength count z) :=
      ⟨Derivation.conjunctionLeft (Derivation.hypothesis List.mem_cons_self)⟩
    have foldRun : D B (H :: Δ) (unary unitFold folded z) :=
      ⟨Derivation.conjunctionRight (Derivation.hypothesis List.mem_cons_self)⟩
    have c := valueUnique poolLength count z ![z] countRun (exact_OpenPoolLengthNil B β (H :: Δ))
    have f := valueUnique unitFold folded z ![z] foldRun (exact_DenseArgumentFoldNil unitWeight)
    have atZero : D B (H :: Δ) (unary left z z) := pairLeft z z z pairZero
    have withCount := outputTransport left z count ![z] (c.map symm) atZero
    exact headTransport left count z folded Fin.elim0 (f.map symm) withCount
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem consCalibrated (n head tail count folded tailCount tailFold : OTerm α)
    (cell : D B Γ (consGraph n head tail))
    (prior : D B Γ (lengthRow tail))
    (countRun : D B Γ (unary poolLength count n))
    (foldRun : D B Γ (unary unitFold folded n))
    (tailCountRun : D B Γ (unary poolLength tailCount tail))
    (tailFoldRun : D B Γ (unary unitFold tailFold tail)) :
    D B Γ (unary left count folded) := by
  obtain ⟨oldRule⟩ := lengthRowUse tail tailCount tailFold prior
  obtain ⟨tc⟩ := tailCountRun
  obtain ⟨tf⟩ := tailFoldRun
  have before : D B Γ (unary left tailCount tailFold) :=
    ⟨Derivation.implicationElimination oldRule (Derivation.conjunctionIntroduction tc tf)⟩
  have headRun : D B Γ (unary unitWeight (suc (suc z)) head) := by
    change D B Γ (programGraph unitWeight (numeral 2) ![head])
    exact literalGraph 2 ![head]
  have merged := exact_DenseArgumentFoldConsRecover unitWeight n head tail (suc (suc z)) tailFold folded
    cell headRun ⟨tf⟩ foldRun
  have actual := unitMergeLeft (suc (suc z)) tailFold folded tailCount
    (unitHeadLeft head (suc (suc z)) headRun) before merged
  have countExpected := exact_OpenPoolLengthCons B α Γ n head tail tailCount cell ⟨tc⟩
  have same := valueUnique poolLength (suc tailCount) count ![n] countExpected countRun
  exact outputTransport left (suc tailCount) count ![folded] same actual

private theorem consRow (n head tail : OTerm α) (cell : D B Γ (consGraph n head tail))
    (prior : D B Γ (lengthRow tail)) : D B Γ (lengthRow n) := by
  apply lengthRowIntro n
  intro β j Δ count folded keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have p := renameInto prior j Δ keep
  rw [lengthRowRename] at p
  let H := unary poolLength count (n.relabel j) ⊓ unary unitFold folded (n.relabel j)
  have result : D B (H :: Δ) (unary left count folded) := by
    have cr : D B (H :: Δ) (unary poolLength count (n.relabel j)) :=
      ⟨Derivation.conjunctionLeft (Derivation.hypothesis List.mem_cons_self)⟩
    have fr : D B (H :: Δ) (unary unitFold folded (n.relabel j)) :=
      ⟨Derivation.conjunctionRight (Derivation.hypothesis List.mem_cons_self)⟩
    apply programCases poolLength ![tail.relabel j] _
    intro γ k Ω tailCount stay ct
    rw [unaryRename]
    have c' := renameInto (addOne H c) k Ω stay
    rw [consGraphRename] at c'
    have p' := renameInto (addOne H p) k Ω stay
    rw [lengthRowRename] at p'
    have cr' := renameInto cr k Ω stay
    have fr' := renameInto fr k Ω stay
    rw [unaryRename] at cr' fr'
    simp only [NumberedWindowInternalSparseDecodeSyntaxProof.unaryInputsRename] at ct
    change D B Ω (unary poolLength tailCount ((tail.relabel j).relabel k)) at ct
    apply programCases unitFold ![(tail.relabel j).relabel k] _
    intro δ l Ξ tailFold carry ft
    rw [unaryRename]
    have c'' := renameInto c' l Ξ carry
    rw [consGraphRename] at c''
    have p'' := renameInto p' l Ξ carry
    rw [lengthRowRename] at p''
    have cr'' := renameInto cr' l Ξ carry
    have fr'' := renameInto fr' l Ξ carry
    have ct' := renameInto ct l Ξ carry
    rw [unaryRename] at cr'' fr'' ct'
    simp only [NumberedWindowInternalSparseDecodeSyntaxProof.unaryInputsRename] at ft
    change D B Ξ (unary unitFold tailFold (((tail.relabel j).relabel k).relabel l)) at ft
    exact consCalibrated _ _ _ _ _ _ _ c'' p'' cr'' fr'' ct' ft
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem constructorsAt : D B Γ (constructors (invariant (α := α))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (invariant (α := α)))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n head tail
  let R := lengthRow tail
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (invariant (α := α)) 2).imp (atIndex (invariant (α := α)) 0)))
  simp only [invariantIndex]
  obtain ⟨done⟩ := consRow (B := B) (Γ := Δ) n head tail
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_OpenPoolLengthUnitFold : OpenPoolLengthUnitFold := by
  intro B α Γ code count folded countRun foldRun
  have base : D B Γ (atCode (invariant (α := α)) z) := by
    rw [invariantCode]
    exact baseRow
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := constructorsAt (B := B) (Γ := Γ)
  have pr : D B Γ (premises (invariant (α := α))) := ⟨Derivation.conjunctionIntroduction base step⟩
  have all := actualOriginalListInductionAtCode B α Γ (invariant (α := α)) code pr
  rw [invariantCode] at all
  obtain ⟨rule⟩ := lengthRowUse code count folded all
  obtain ⟨countRun⟩ := countRun
  obtain ⟨foldRun⟩ := foldRun
  exact ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction countRun foldRun)⟩
#print axioms exact_OpenPoolLengthUnitFold
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthFoldProofV1
