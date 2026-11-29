module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof

/-! Observe the actual source and destination drops under a shared local prefix.
Frozen target SHA-256 `92bf3cbd4f588e8141c5ec9a4f8695fd036740d8825c9d85c6166be74152b0c4`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof (iffBackward)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename quadInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1 (dropOneContext)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalDropShift)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1 (stackLexicalContext prefixFrameGuard)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
  (exact_PrefixFrameRows exact_StackLexicalContextInitial exact_StackLexicalContextPush)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1 (exact_OpenLexicalDropRepeat)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_DroppedFrameReports : DroppedFrameReports := by
  intro scalar B α Γ entries depth src dst rawSrc rawDst source target
  let tape : Fin 4 → OTerm α := ![entries,depth,src,dst]
  let pair := rawCons rawSrc rawDst
  have readSrc : G B Γ dropFrameSource rawSrc tape := by
    apply compositionValue dropContext ![.projection 1,.projection 2] rawSrc tape ![depth,src] source
    intro i
    exact Fin.cases (projectionValue 1 tape) (Fin.cases (projectionValue 2 tape) (fun j => Fin.elim0 j)) i
  have readDst : G B Γ dropFrameDest rawDst tape := by
    apply compositionValue dropContext ![.projection 1,.projection 3] rawDst tape ![depth,dst] target
    intro i
    exact Fin.cases (projectionValue 1 tape) (Fin.cases (projectionValue 3 tape) (fun j => Fin.elim0 j)) i
  have paired : G B Γ dropFramePair pair tape :=
    consOfGraph dropFrameSource dropFrameDest rawSrc rawDst tape readSrc readDst
  let args : Fin 2 → Program 4 := ![.projection 0,dropFramePair]
  have inputs (i : Fin 2) : G B Γ (args i) ((![entries,pair] : Fin 2 → OTerm α) i) tape :=
    Fin.cases (projectionValue 0 tape) (Fin.cases paired (fun j => Fin.elim0 j)) i
  have block :
      G B Γ (droppedFrameGuard scalar) (suc z) tape ↔ G B Γ (prefixFrameGuard scalar) (suc z) ![entries,pair] :=
    ⟨fun h => compositionRecover (prefixFrameGuard scalar) args (suc z) tape ![entries,pair] h inputs,
      fun h => compositionValue (prefixFrameGuard scalar) args (suc z) tape ![entries,pair] h inputs⟩
  exact block.trans (exact_PrefixFrameRows scalar B α Γ entries rawSrc rawDst)

theorem exact_DroppedFrameCases : DroppedFrameCases := by
  intro scalar B α Γ entries depth src dst goal held use
  apply programCases dropContext ![depth,src] goal
  intro β j Δ s keep source
  simp only [binaryInputsRename] at source
  apply programCases dropContext ![depth.relabel j,dst.relabel j] (goal.relabel j)
  intro γ k Ξ t stay target
  simp only [binaryInputsRename,Term.relabel_relabel] at target
  let m := k ∘ j
  have retain := keepsComp Γ Δ Ξ j k keep stay
  have read := renameInto source k Ξ stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at read
  have report := renameInto held m Ξ retain
  simp only [programRename,quadInputsRename,sucRelabel,zRelabel] at report
  have frame := (exact_DroppedFrameReports scalar B γ Ξ (entries.relabel m) (depth.relabel m)
    (src.relabel m) (dst.relabel m) (s.relabel k) t read target).mp report
  rw [formulaRelabelComposition]
  exact use γ m Ξ (s.relabel k) t retain read target frame

private theorem dropZero (x : OTerm α) : G B Γ dropContext x ![z,x] :=
  iffBackward (exact_OpenLexicalDropRepeat B α Γ x ![z,x]) (repeatZeroValue dropOneContext x)

theorem exact_LexicalStackFrameIntro : LexicalStackFrameIntro := by
  intro scalar B α Γ entries src dst checked
  exact conjunctionAccept (stackLexicalContext scalar) (droppedFrameGuard scalar) ![entries,z,src,dst]
    (exact_StackLexicalContextInitial scalar B α Γ entries src dst checked)
    ((exact_DroppedFrameReports scalar B α Γ entries z src dst src dst (dropZero src) (dropZero dst)).mpr checked)

private theorem dropPush (scalar : Program 1) (entries depth src dst dom : OTerm α)
    (held : G B Γ (droppedFrameGuard scalar) (suc z) ![entries,depth,src,dst]) :
    G B Γ (droppedFrameGuard scalar) (suc z) ![entries,suc depth,rawCons dom src,rawCons dom dst] := by
  let goal := programGraph (droppedFrameGuard scalar) (suc z) ![entries,suc depth,rawCons dom src,rawCons dom dst]
  apply exact_DroppedFrameCases scalar B α Γ entries depth src dst goal held
  intro β j Δ s t _ source target checked
  let n := depth.relabel j
  let x := dom.relabel j
  let oldSrc := src.relabel j
  let oldDst := dst.relabel j
  have left := (exact_LexicalDropShift B β Δ n x oldSrc s).mpr source
  have right := (exact_LexicalDropShift B β Δ n x oldDst t).mpr target
  simp only [goal,programRename,quadInputsRename,sucRelabel,zRelabel,rawConsRename]
  exact (exact_DroppedFrameReports scalar B β Δ (entries.relabel j) (suc n)
    (rawCons x oldSrc) (rawCons x oldDst) s t left right).mpr checked

theorem exact_LexicalStackFramePush : LexicalStackFramePush := by
  intro scalar B α Γ entries depth src dst dom current
  obtain ⟨reports⟩ := conjunctionRecover (stackLexicalContext scalar) (droppedFrameGuard scalar)
    ![entries,depth,src,dst] current
  exact conjunctionAccept (stackLexicalContext scalar) (droppedFrameGuard scalar)
    ![entries,suc depth,rawCons dom src,rawCons dom dst]
    (exact_StackLexicalContextPush scalar B α Γ entries depth src dst dom ⟨.conjunctionLeft reports⟩)
    (dropPush scalar entries depth src dst dom ⟨.conjunctionRight reports⟩)

#print axioms exact_DroppedFrameReports
#print axioms exact_DroppedFrameCases
#print axioms exact_LexicalStackFrameIntro
#print axioms exact_LexicalStackFramePush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1
