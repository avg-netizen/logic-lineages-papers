module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The physical application branch of one accepted typed frame.
Frozen target SHA-256 `85a05bf27adccf0a36adde128510d36ba30b6e35add62ceb3f52600afa9d61b7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedFrameInstance)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
  (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2 (exact_StackMatrixFrameNonbound)
open Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2 (exact_MatrixApplicationCases)
open Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem auxiliaryOff (dom cod fn arg : OTerm α) :
    G B Γ boundShape z ![auxiliaryTerm dom cod fn arg] :=
  nodeTagReject 1 2 (numeral 6) [dom,cod,fn,arg]
    (rejectBackwardOrder (numeral 6) (numeral 1)
      (successorOrder (numeral 0) (numeral 5) (zeroBelowSuccessor (numeral 4))))

private theorem frameRename {β : Type} (j : α → β) (src dst bare : OTerm α) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

theorem exact_AdmittedMatrixApplicationImageCases : AdmittedMatrixApplicationImageCases := by
  intro scalar least H B α Γ src dst bare dom cod fn arg q r selected goal srcAddr dstAddr live use
  let seed := stackMatrixFrameSeed H
  let cursor := cursorSeed seed
  let raw := auxiliaryTerm dom cod fn arg
  have accepted := (exact_AdmittedFrameInstance scalar least seed B α Γ src dst bare q r).mp live
  have core := (exact_FrameInstancePositive scalar (frameInstanceCore least cursor)
    B α Γ src dst bare q r).mp accepted.2
  apply programCases cursor ![bare,raw] goal
  intro β j Δ image keep moved
  let s := src.relabel j
  let d := dst.relabel j
  let env := bare.relabel j
  let domain := dom.relabel j
  let result := cod.relabel j
  let f₀ := fn.relabel j
  let a₀ := arg.relabel j
  let x := q.relabel j
  let y := r.relabel j
  let selectedNow := selected.relabel j
  have fromAddr := renameInto srcAddr j Δ keep
  rw [addressReportRename,auxiliaryRename] at fromAddr
  have toAddr := renameInto dstAddr j Δ keep
  rw [addressReportRename] at toAddr
  have coreNow := renameInto core.1 j Δ keep
  simp only [programRename,tripleInputsRename,frameRename,sucRelabel,zRelabel] at coreNow
  simp only [binaryInputsRename,raw,auxiliaryRename] at moved
  have computed := ((exact_FrameInstanceReports least cursor B β Δ s d env x y
    s d result result (auxiliaryTerm domain result f₀ a₀) selectedNow image
    fromAddr toAddr moved).mp coreNow).2.2.2
  have matrix := (exact_StackMatrixFrameNonbound H B β Δ env
    (auxiliaryTerm domain result f₀ a₀) image (auxiliaryOff domain result f₀ a₀)).mp moved
  have checked := renameInto accepted.1 j Δ keep
  simp only [programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel] at checked
  apply exact_MatrixApplicationCases (stackMatrixBound H) B β Δ env z domain result f₀ a₀
    image (goal.relabel j) matrix
  intro γ k omega f a stay fnRun argRun shell
  let m := k ∘ j
  have both (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ omega := by
    rw [← formulaRelabelComposition j k p]
    exact stay _ (keep p hp)
  have processed := renameInto computed k omega stay
  simp only [programRename,tripleInputsRename,sucRelabel] at processed
  let target := auxiliaryTerm (domain.relabel k) (result.relabel k) f a
  let tape : Fin 3 → OTerm γ := ![d.relabel k,result.relabel k,image.relabel k]
  let finalTape : Fin 3 → OTerm γ := ![d.relabel k,result.relabel k,target]
  have patched := inputsTransport least (suc (selectedNow.relabel k)) tape finalTape
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases shell (fun j => Fin.elim0 j))) i)
    processed
  have held := renameInto checked k omega stay
  simp only [programRename,sucRelabel,zRelabel] at held
  let before : Fin 1 → OTerm β := Fin.cons (frameTerm s d env) (fun i => Fin.elim0 i)
  have normalize : (fun i => (before i).relabel k) =
      (![frameTerm (s.relabel k) (d.relabel k) (env.relabel k)] : Fin 1 → OTerm γ) := by
    funext i
    obtain rfl := Fin.eq_zero i
    change (frameTerm s d env).relabel k = _
    exact frameRename k s d env
  change G B omega (checkedFrame scalar) (suc z) (fun i => (before i).relabel k) at held
  rw [normalize] at held
  have finished := use γ m omega f a both
    (by simpa only [m,s,d,env,Term.relabel_relabel] using held)
    (by simpa only [m,env,f₀,zRelabel,Term.relabel_relabel,stackMatrixSeed] using fnRun)
    (by simpa only [m,env,a₀,zRelabel,Term.relabel_relabel,stackMatrixSeed] using argRun)
    (by simpa only [m,finalTape,target,d,domain,result,selectedNow,Term.relabel_relabel] using patched)
  simpa only [m,formulaRelabelComposition] using finished

#print axioms exact_AdmittedMatrixApplicationImageCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedApplicationProofV1
