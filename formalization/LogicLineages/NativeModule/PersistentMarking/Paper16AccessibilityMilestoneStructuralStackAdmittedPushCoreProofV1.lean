module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The admitted environment preserves the full pushed-bound row.
Frozen target SHA-256 `a1d07b16675cb37d94af8394ac0a368ed50e2fc9dcc2f2bb677a8f8b3428217c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedPush validatedStack)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushProofV1 (exact_ValidatedPushCanonical)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedFrameInstance)
open Paper16AccessibilityMilestoneStructuralStackAdmittedCasesProofV1
  (exact_AdmittedInstanceAtZero exact_AdmittedInstanceErase)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1 (exact_CheckedFramePop)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreTargetsV1

attribute [local irreducible] programGraph frameInstanceCore cursorSeed stackInstance
  admittedFrameCore validatedPush checkedFrame
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private abbrev F (p : Formula α) := Nonempty (Derivation B Γ p)

private theorem copiedCons (x y x' y' : OTerm α)
    (hx : F (B := B) (Γ := Γ) (eqn x x')) (hy : F (B := B) (Γ := Γ) (eqn y y')) :
    F (B := B) (Γ := Γ) (eqn (rawCons x y) (rawCons x' y')) := by
  have call := inputsTransport fieldCons (rawCons x y) ![x,y] ![x',y']
    (fun i => Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)) i) (consGraph x y)
  exact valueUnique fieldCons (rawCons x y) (rawCons x' y') ![x',y'] call (consGraph x' y')

private theorem frameDestinationEq (src dst dst' bare : OTerm α)
    (eq : F (B := B) (Γ := Γ) (eqn dst dst')) :
    F (B := B) (Γ := Γ) (eqn (frameTerm src dst bare) (frameTerm src dst' bare)) := by
  have inside := copiedCons dst (rawCons bare z) dst' (rawCons bare z) eq ⟨refl _⟩
  exact copiedCons src _ src _ ⟨refl _⟩ inside

private theorem retape (P : Program 3) (old new q r : OTerm α)
    (same : F (B := B) (Γ := Γ) (eqn old new)) (held : G B Γ P (suc z) ![old,q,r]) :
    G B Γ P (suc z) ![new,q,r] :=
  headTransport P (suc z) old new ![q,r] same held

set_option maxHeartbeats 200000 in
theorem exact_AdmittedOlderInstance : AdmittedOlderInstance := by
  intro scalar cv least seed B α Γ ty arg e s q pred r Old New push live prior
  let goal := programGraph New (suc z) ![e,pred,r]
  refine exact_ValidatedPushCanonical scalar cv B α Γ ty arg e s goal push ?_ ?_
  · intro β j Δ _ _ _ keep _ _ _ _ isZero _
    have known := renameInto prior j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at known
    simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact (exact_AdmittedInstanceAtZero scalar least seed B β Δ (e.relabel j)
      (pred.relabel j) (r.relabel j) isZero).mpr known
  · intro β j Δ src dst priorDst bare _ _ keep _ _ _ _ agrees eqPrev eqFrame
    let domain := ty.relabel j
    let value := arg.relabel j
    let priorFrame := frameTerm src priorDst bare
    let contents := rawCons (rawCons domain value) bare
    let present := frameTerm (rawCons domain src) dst contents
    let v := s.relabel j
    let x := q.relabel j
    let y := r.relabel j
    let next := pred.relabel j
    have used := renameInto live j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at used
    have formed := retape New v present x y eqFrame used
    have checked := (exact_AdmittedFrameInstance scalar least seed B β Δ
      (rawCons domain src) dst contents x y).mp formed
    have reduced := exact_CheckedFramePop scalar B β Δ src dst bare domain value checked.1
    have transfer := frameDestinationEq (B := B) (Γ := Δ) src dst priorDst bare (agrees.map symm)
    have checkedOld : G B Δ (checkedFrame scalar) (suc z) ![priorFrame] :=
      headTransport (checkedFrame scalar) (suc z) (frameTerm src dst bare) priorFrame
        Fin.elim0 transfer reduced
    have known := renameInto prior j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at known
    let ve := e.relabel j
    have oldAtFrame := retape Old ve priorFrame next y eqPrev known
    have admittedAtFrame := (exact_AdmittedFrameInstance scalar least seed B β Δ
      src priorDst bare next y).mpr ⟨checkedOld,oldAtFrame⟩
    simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact retape New priorFrame ve next y (eqPrev.map symm) admittedAtFrame

#print axioms exact_AdmittedOlderInstance

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreProofV1
