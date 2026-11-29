module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1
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

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1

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
open Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1 (dropOneContext)
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalDropShift)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextProofV1 (exact_PrefixContextInit exact_PrefixContextPush)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1 (dropFrameSource dropFrameDest dropFramePair)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1 (exact_OpenLexicalDropRepeat)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatchedDropReports : MatchedDropReports := by
  intro R B α Γ entries depth src dst rawSrc rawDst source target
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
      G B Γ (matchedDropGuard R) (suc z) tape ↔ G B Γ R (suc z) ![entries,pair] :=
    ⟨fun h => compositionRecover R args (suc z) tape ![entries,pair] h inputs,
      fun h => compositionValue R args (suc z) tape ![entries,pair] h inputs⟩
  exact block

theorem exact_MatchedDropCases : MatchedDropCases := by
  intro R B α Γ entries depth src dst goal held use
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
  have frame := (exact_MatchedDropReports R B γ Ξ (entries.relabel m) (depth.relabel m)
    (src.relabel m) (dst.relabel m) (s.relabel k) t read target).mp report
  rw [formulaRelabelComposition]
  exact use γ m Ξ (s.relabel k) t retain read target frame

private theorem dropZero (x : OTerm α) : G B Γ dropContext x ![z,x] :=
  iffBackward (exact_OpenLexicalDropRepeat B α Γ x ![z,x]) (repeatZeroValue dropOneContext x)

theorem exact_MatchedDropContextInit : MatchedDropContextInit := by
  intro R B α Γ entries src dst checked
  exact conjunctionAccept (prefixContext R) (matchedDropGuard R) ![entries,z,src,dst]
    (exact_PrefixContextInit R B α Γ entries src dst checked)
    ((exact_MatchedDropReports R B α Γ entries z src dst src dst (dropZero src) (dropZero dst)).mpr checked)

private theorem dropPush (R : Program 2) (entries depth src dst dom : OTerm α)
    (held : G B Γ (matchedDropGuard R) (suc z) ![entries,depth,src,dst]) :
    G B Γ (matchedDropGuard R) (suc z) ![entries,suc depth,rawCons dom src,rawCons dom dst] := by
  let goal := programGraph (matchedDropGuard R) (suc z) ![entries,suc depth,rawCons dom src,rawCons dom dst]
  apply exact_MatchedDropCases R B α Γ entries depth src dst goal held
  intro β j Δ s t _ source target checked
  let n := depth.relabel j
  let x := dom.relabel j
  let oldSrc := src.relabel j
  let oldDst := dst.relabel j
  have left := (exact_LexicalDropShift B β Δ n x oldSrc s).mpr source
  have right := (exact_LexicalDropShift B β Δ n x oldDst t).mpr target
  simp only [goal,programRename,quadInputsRename,sucRelabel,zRelabel,rawConsRename]
  exact (exact_MatchedDropReports R B β Δ (entries.relabel j) (suc n)
    (rawCons x oldSrc) (rawCons x oldDst) s t left right).mpr checked

theorem exact_MatchedDropContextPush : MatchedDropContextPush := by
  intro R B α Γ entries depth src dst dom current
  obtain ⟨reports⟩ := conjunctionRecover (prefixContext R) (matchedDropGuard R)
    ![entries,depth,src,dst] current
  exact conjunctionAccept (prefixContext R) (matchedDropGuard R)
    ![entries,suc depth,rawCons dom src,rawCons dom dst]
    (exact_PrefixContextPush R B α Γ entries depth src dst dom ⟨.conjunctionLeft reports⟩)
    (dropPush R entries depth src dst dom ⟨.conjunctionRight reports⟩)

#print axioms exact_MatchedDropReports
#print axioms exact_MatchedDropCases
#print axioms exact_MatchedDropContextInit
#print axioms exact_MatchedDropContextPush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1
