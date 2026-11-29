module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicLeastShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (programRename headTransport outputTransport valueUnique equalEqn)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalAtomicRefinementObjectTargets (packedBottomTerm)
open NumberedWindowInternalAtomicRefinementObjectChecks (exact_OpenAtomicRecognition)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress rebuildAddress)
open NumberedWindowInternalLiteralAtomicAddressDecodeProof (nodeAsGuard)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast atomicTest)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (exact_OpenAtomicLeastReport)
open NumberedWindowInternalLiteralAtomicLeastShapeProof
  (bottomAtom queryAtInput exact_OpenLiteralAtomicGuardedLeastSingleton)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (exact_OpenSelectedJoinedRawWindows)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_ConstructorHeadReport)
open Paper16AccessibilityMilestoneConstructorStepInstallationProofV1 (exact_SelectedConstructorsInstallation)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneBoundStepProofV2 (headOfLeastSource bottomKeyType)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneCommonTupleConstructorRootTargetsV1

attribute [local irreducible] programGraph

theorem exact_ActualConstructorInstallation : ActualConstructorInstallation := by
  intro S K W A C slotGuard oldRaw rawEq seed extrasFuel
  exact exact_SelectedConstructorsInstallation S K W A _ C slotGuard extrasFuel oldRaw
    rfl rfl rawEq

theorem exact_HeaderSourceHeadCellCases : HeaderSourceHeadCellCases := by
  intro S K W A c P L₁ headEq leastEq α Γ ctx ty q src goal _carried head selected use
  let B := sourceBody A.presentation c
  have head' := head
  rw [headEq] at head'
  apply exact_ConstructorHeadReport B α Γ _ goal head'
  intro β j Δ tag key which keep read cell
  rw [renameAddress] at read
  have literal := exact_OriginalLiteralAddressReport (B := B) (Γ := Δ)
    (ctx.relabel j) (ty.relabel j) (src.relabel j)
  obtain ⟨report⟩ := literal
  have canonical := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight report))
  have same := valueUnique rawLeast key (src.relabel j) ![_] read ⟨canonical⟩
  have atSrc := headTransport cellHead (numeral tag) key (src.relabel j) ![] same cell
  have chosen := renameInto selected j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at chosen
  rw [leastEq] at chosen
  obtain ⟨both⟩ := exact_OpenAtomicLeastReport (headerLeast L₁)
    (ctx.relabel j) (ty.relabel j) (q.relabel j) (src.relabel j) chosen
  have atQ := headOfLeastSource L₁ (ctx.relabel j) (ty.relabel j) (q.relabel j)
    (src.relabel j) tag ⟨Derivation.conjunctionLeft both⟩ atSrc
  exact use β j Δ tag keep which atQ

theorem exact_HeaderBottomRootCase : HeaderBottomRootCase := by
  intro S K W A c P Q Qr C₀ W₀ L₁ s base Tg V TV baseM Ann leaf rawEq leastEq stored
    τ _listed α Γ ctx ty q w r src dst reports _facts _root shaped
  let B := sourceBody A.presentation c
  have held := reports.raw
  rw [rawEq] at held
  have inner := exact_ExtErase S K C₀ A.contextGuard A.typeGuard A.scalar W₀ A.least
    _ Qr _ B α Γ ctx ty q w r held
  have window := (exact_OpenSelectedJoinedRawWindows s base Tg V TV baseM leaf
    (lambdaFallback (headOther (typedConstructorFrames Ann))) ctx ty q w r inner).2
  apply exact_OpenLiteralRootPayload 3 1 z r z _ (nodeAsGuard 3 1 r shaped)
  intro β j Δ fields keep len eqr _
  rcases fields with _ | ⟨f,_ | ⟨g,rest⟩⟩ <;> simp at len
  rw [atomRename,renameAddress]
  have sameR : D A.presentation c Δ (eqn (r.relabel j) (bottomTerm f)) := eqr
  have win := renameInto window j Δ keep
  rw [windowRename] at win
  have typeEq := bottomKeyType s base Tg V TV baseM stored
    (ctx.relabel j) (ty.relabel j) (r.relabel j) f win sameR
  have chosen := renameInto reports.after j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at chosen
  rw [leastEq] at chosen
  have tested := headTransport atomicTest (suc z) (bottomTerm f) (r.relabel j) ![]
    (sameR.map symm) (bottomAtom f)
  obtain ⟨leastSame⟩ := exact_OpenLiteralAtomicGuardedLeastSingleton (headerLeast L₁)
    (ctx.relabel j) (ty.relabel j) (r.relabel j) (dst.relabel j) chosen
    (queryAtInput (r.relabel j) (dst.relabel j) tested)
  obtain ⟨rawSame⟩ := sameR
  have final : D A.presentation c Δ (eqn (dst.relabel j) (bottomTerm f)) :=
    ⟨trans (symm leastSame) rawSame⟩
  let target := NumberedWindowInternalFreshProbeParsedEmitterObjectTargets.addressTerm
    (ctx.relabel j) (ty.relabel j) (dst.relabel j)
  have literal := exact_OriginalLiteralAddressReport (B := B) (Γ := Δ)
    (ctx.relabel j) (ty.relabel j) (dst.relabel j)
  have rebuilt := rebuildAddress target (ctx.relabel j) (ty.relabel j) (dst.relabel j)
    (ctx.relabel j) f (bottomTerm f) literal ⟨refl _⟩ typeEq final
  have packed : Nonempty (Derivation B Δ
      (equal target (packedBottomTerm (ctx.relabel j) f))) := by
    rw [equalEqn]
    exact rebuilt
  obtain ⟨recognized⟩ := exact_OpenAtomicRecognition.2 B β Δ target (ctx.relabel j) f packed
  exact ⟨Derivation.conjunctionRight recognized⟩

#print axioms exact_ActualConstructorInstallation
#print axioms exact_HeaderSourceHeadCellCases
#print axioms exact_HeaderBottomRootCase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1
