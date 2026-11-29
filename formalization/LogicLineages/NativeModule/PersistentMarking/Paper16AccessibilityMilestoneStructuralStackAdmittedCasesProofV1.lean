module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenBodyProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Open partition of an arbitrary actual admitted instance.
Frozen target SHA-256 `4b07f04dd80a9dfed489ded7b006c0ee926140d96711b99d9db2bcb77f3d9fb8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue valueUnique outputTransport headTransport programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverHeaderFieldsSelectorsProof (selectorCases)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenBodyProof (readPackedBody)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrame admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackAdmittedCasesTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackIdentity stackGuard atInput stackInstance)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_AdmittedInstanceAtZero : AdmittedInstanceAtZero := by
  intro scalar least seed B α Γ e q r eq
  let xs : Fin 3 → OTerm α := ![e,q,r]
  let C := frameInstanceCore least (cursorSeed seed)
  let D := admittedFrameCore scalar least seed
  let I := stackGuard scalar
  have gate : G B Γ (.projection 0) z xs :=
    outputTransport (.projection 0) e z xs eq (projectionValue 0 xs)
  exact ⟨fun h => zeroBranchIntro (.projection 0) stackIdentity (conjunction C I) (suc z) xs gate
      (zeroBranchElim (.projection 0) stackIdentity (conjunction D I) (suc z) xs gate h),
    fun h => zeroBranchIntro (.projection 0) stackIdentity (conjunction D I) (suc z) xs gate
      (zeroBranchElim (.projection 0) stackIdentity (conjunction C I) (suc z) xs gate h)⟩

theorem exact_AdmittedInstanceCases : AdmittedInstanceCases := by
  intro scalar least seed B α Γ e q r goal old new held empty framed
  apply optionGraphCases (.projection 0) ![e] goal
  · intro β j Δ keep atZero
    rw [unaryInputsRename] at atZero
    let value := e.relabel j
    have eq := valueUnique (.projection 0) value z (![value] : Fin 1 → OTerm β)
      (projectionValue 0 (![value] : Fin 1 → OTerm β)) atZero
    have run := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at run
    exact empty β j Δ keep eq
      ((exact_AdmittedInstanceAtZero scalar least seed B β Δ value (q.relabel j) (r.relabel j) eq).mp run)
  · intro β j Δ prior keep positive
    rw [unaryInputsRename] at positive
    let value := e.relabel j
    let xs : Fin 3 → OTerm β := ![value,q.relabel j,r.relabel j]
    let C := frameInstanceCore least (cursorSeed seed)
    let D := admittedFrameCore scalar least seed
    let I := stackGuard scalar
    let P := atInput (admittedFrame scalar) 0
    have eq := valueUnique (.projection 0) value (suc prior) (![value] : Fin 1 → OTerm β)
      (projectionValue 0 (![value] : Fin 1 → OTerm β)) positive
    have gate : G B Δ (.projection 0) (suc prior) xs :=
      outputTransport (.projection 0) value (suc prior) xs eq (projectionValue 0 xs)
    have run := renameInto held j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at run
    obtain ⟨parts⟩ := conjunctionRecover D I xs
      (successorBranchElim (.projection 0) stackIdentity (conjunction D I) (suc z) prior xs gate run)
    obtain ⟨core⟩ := conjunctionRecover P C xs ⟨Derivation.conjunctionLeft parts⟩
    have oldRun : G B Δ old (suc z) xs :=
      successorBranchIntro (.projection 0) stackIdentity (conjunction C I) (suc z) prior xs gate
        (conjunctionAccept C I xs ⟨Derivation.conjunctionRight core⟩ ⟨Derivation.conjunctionRight parts⟩)
    have shell : G B Δ (admittedFrame scalar) (suc z) ![value] := by
      apply compositionRecover (admittedFrame scalar) (fun _ : Fin 1 => .projection 0)
        (suc z) xs ![value] ⟨Derivation.conjunctionLeft core⟩
      intro i
      obtain rfl := Fin.eq_zero i
      exact projectionValue 0 xs
    obtain ⟨frame⟩ := conjunctionRecover (exactBody 3) (checkedFrame scalar) ![value] shell
    have exactWidth : G B Δ (exactBody 3) (suc z) ![value] := ⟨Derivation.conjunctionLeft frame⟩
    have typed : G B Δ (checkedFrame scalar) (suc z) ![value] := ⟨Derivation.conjunctionRight frame⟩
    apply selectorCases B 3 β Δ value (.projection 0) (goal.relabel j)
    intro γ k omega entries stay length reports
    rcases entries with _ | ⟨src,_ | ⟨dst,_ | ⟨bare,_ | ⟨extra,rest⟩⟩⟩⟩ <;> simp at length
    let m := k ∘ j
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ omega := by
      rw [← formulaRelabelComposition j k f]
      exact stay _ (keep f hf)
    let q₀ := value.relabel k
    have accepted := renameInto exactWidth k omega stay
    simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at accepted
    have id : G B omega (.projection 0) q₀ ![q₀] :=
      projectionValue 0 (![q₀] : Fin 1 → OTerm γ)
    have known := readPackedBody B 3 γ omega q₀ (.projection 0) [src,dst,bare] rfl
      (makeUnary (exactBody 3) (.projection 0) (suc z) q₀ q₀ accepted id) reports
    have shape := valueUnique (.projection 0) q₀ (frameTerm src dst bare) ![q₀] id known
    have admitted := renameInto typed k omega stay
    simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at admitted
    have checked : G B omega (checkedFrame scalar) (suc z) ![frameTerm src dst bare] :=
      headTransport (checkedFrame scalar) (suc z) q₀ (frameTerm src dst bare) Fin.elim0 shape admitted
    have fromOld := renameInto oldRun k omega stay
    simp only [programRename,xs,tripleInputsRename,sucRelabel,zRelabel,Term.relabel_relabel] at fromOld
    rw [formulaRelabelComposition j k goal]
    exact framed γ m omega src dst bare both
      (by simpa only [q₀,value,m,Term.relabel_relabel] using shape) checked
      (by simpa only [value,m,Term.relabel_relabel] using fromOld)

theorem exact_AdmittedInstanceErase : AdmittedInstanceErase := by
  intro scalar least seed B α Γ e q r held
  let old := stackInstance scalar (frameInstanceCore least (cursorSeed seed))
  let goal := programGraph old (suc z) ![e,q,r]
  apply exact_AdmittedInstanceCases scalar least seed B α Γ e q r goal held
  · intro β j Δ keep _ h
    simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact h
  · intro β j Δ src dst bare keep _ _ h
    simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact h

#print axioms exact_AdmittedInstanceAtZero
#print axioms exact_AdmittedInstanceCases
#print axioms exact_AdmittedInstanceErase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1

