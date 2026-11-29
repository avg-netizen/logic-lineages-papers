module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeSyntaxProofV1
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
The actual poolLength output is bounded by its original dense input code. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeProofV1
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
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeSyntaxProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldValueProofV1 (exact_DenseArgumentFoldNil)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureFoldRecoverProofV1 (exact_DenseArgumentFoldConsRecover)
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (successorWeak)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsProofV1 (exact_OpenDenseConsBounds)
private abbrev invariant {α : Type} : Formula (α ⊕ Fin 1) := codeRow (.var (.inr 0))
private theorem invariantCode {α : Type} (code : OTerm α) :
    atCode (invariant (α := α)) code = codeRow code := by
  rw [atCode,instantiate,bindEmbedding]
  change (codeRow (FirstOrder.Language.Term.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))).subst _ = _
  rw [codeRowSubst]
  simp only [varBind]
private theorem invariantIndex {α : Type} (i : Fin 3) :
    atIndex (invariant (α := α)) i = codeRow (.var (.inr i)) := by
  unfold atIndex
  change (codeRow (FirstOrder.Language.Term.var (.inr (0 : Fin 1)) : OTerm (α ⊕ Fin 1))).relabel _ = _
  rw [codeRowRename]
  rfl
private theorem baseRow : D B Γ (codeRow z) := by
  apply codeRowIntro z
  intro β j Δ count keep
  rw [zRelabel]
  let H := unary poolLength count z
  have held : D B (H :: Δ) (unary poolLength count z) := ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨equal⟩ := valueUnique poolLength z count ![z] (exact_OpenPoolLengthNil B β (H :: Δ)) held
  have initial : Derivation B (H :: Δ) (ltF z (suc z)) := equalToNext (refl z)
  exact ⟨Derivation.implicationIntroduction (orderLeft _ equal initial)⟩
private theorem consRow (n head tail : OTerm α) (cell : D B Γ (consGraph n head tail))
    (prior : D B Γ (codeRow tail)) : D B Γ (codeRow n) := by
  apply codeRowIntro n
  intro β j Δ count keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have p := renameInto prior j Δ keep
  rw [codeRowRename] at p
  let H := unary poolLength count (n.relabel j)
  have held : D B (H :: Δ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have result : D B (H :: Δ) (ltF count (suc (n.relabel j))) := by
    apply programCases poolLength ![tail.relabel j] _
    intro γ k Ω tailCount stay report
    simp only [orderRename,sucRelabel]
    simp only [NumberedWindowInternalSparseDecodeSyntaxProof.unaryInputsRename] at report
    change D B Ω (unary poolLength tailCount ((tail.relabel j).relabel k)) at report
    have c' := renameInto (addOne H c) k Ω stay
    rw [consGraphRename] at c'
    have p' := renameInto (addOne H p) k Ω stay
    rw [codeRowRename] at p'
    have h' := renameInto held k Ω stay
    rw [unaryRename] at h'
    obtain ⟨rule⟩ := codeRowUse ((tail.relabel j).relabel k) tailCount p'
    obtain ⟨report'⟩ := report
    have tailBound : D B Ω (ltF tailCount (suc ((tail.relabel j).relabel k))) :=
      ⟨Derivation.implicationElimination rule report'⟩
    have nextBound := successorWeak tailCount ((tail.relabel j).relabel k) tailBound
    obtain ⟨bounds⟩ := exact_OpenDenseConsBounds B γ Ω _ _ _ c'
    have nextCode := successorOrder _ _ ⟨Derivation.conjunctionRight bounds⟩
    obtain ⟨limited⟩ := weakTrans (suc tailCount) (suc ((tail.relabel j).relabel k))
      ((n.relabel j).relabel k) nextBound nextCode
    have expected := exact_OpenPoolLengthCons B γ Ω _ _ _ tailCount c' ⟨report'⟩
    obtain ⟨equal⟩ := valueUnique poolLength (suc tailCount) (count.relabel k)
      ![(n.relabel j).relabel k] expected h'
    exact ⟨orderLeft _ equal limited⟩
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩
private theorem constructorsAt : D B Γ (constructors (invariant (α := α))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (invariant (α := α)))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n head tail
  let R := codeRow tail
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (invariant (α := α)) 2).imp (atIndex (invariant (α := α)) 0)))
  simp only [invariantIndex]
  obtain ⟨done⟩ := consRow (B := B) (Γ := Δ) n head tail
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩
theorem exact_OpenPoolLengthCodeBound : OpenPoolLengthCodeBound := by
  intro B α Γ code count held
  have base : D B Γ (atCode (invariant (α := α)) z) := by
    rw [invariantCode]
    exact baseRow
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := constructorsAt (B := B) (Γ := Γ)
  have pr : D B Γ (premises (invariant (α := α))) := ⟨Derivation.conjunctionIntroduction base step⟩
  have all := actualOriginalListInductionAtCode B α Γ (invariant (α := α)) code pr
  rw [invariantCode] at all
  obtain ⟨rule⟩ := codeRowUse code count all
  obtain ⟨held⟩ := held
  exact ⟨Derivation.implicationElimination rule held⟩
#print axioms exact_OpenPoolLengthCodeBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeProofV1
