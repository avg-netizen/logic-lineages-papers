module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCompiledRootProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

/-! Frozen 71261bf1. The original five-root executable recognizes the
same positive Stat witness after the scope-sensitive canonical check. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (exact_OpenSelectedJoinedRawWindows)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootReports)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardProofV1 (exact_GuardedHeadRulesForward)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawOpenProofV1 (exact_SelectRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw compiledStat)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (otherRoot)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk impI mp)
open Paper16AccessibilityMilestoneWrappedJoinedStatCompiledRootProofV2 (exact_OpenStatCompiledRoot)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem outOfContext (cv tv : Program 1) (test raw : Program 5) (ctx ty q w r : OTerm α)
    (no : D B Γ (unary cv (suc z) ctx).not)
    (run : D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r])) :
    D B Γ (programGraph (statRaw cv tv test raw) (suc z) ![ctx,ty,q,w,r]) := by
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let first : Program 5 := .composition cv ![.projection 0]
  let second : Program 5 := .composition tv ![.projection 1]
  let P := programGraph first (suc z) xs
  have failed : D B Γ P.not := by
    apply impI
    have checked : D B (P :: Γ) P := hyp
    have c : D B (P :: Γ) (unary cv (suc z) ctx) := by
      apply compositionRecover cv ![.projection 0] (suc z) xs ![ctx] checked
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 0 xs
    exact mp (wk no) c
  have zero : D B Γ (programGraph (scopedLabelTest cv tv) z xs) :=
    zeroBranchIntro (normalize first) (constantZero 5) (normalize second) z xs
      (normalizeReject first xs failed) (constantZeroValue xs)
  let gate := branch (rawRootAt 4 1) (NumberedWindowInternalFreshProbeDispatchProgram.literal 5 1) test
  exact zeroBranchIntro (scopedLabelTest cv tv) raw (conjunction raw gate) (suc z) xs zero run

set_option maxHeartbeats 1050000 in
theorem exact_OpenCommonStatReattachment : OpenCommonStatReattachment := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path wrapped decl headers tvOK ranks mark lower installed B α Γ ctx ty q w r payload part
    original envelope frame packing guard held
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let G := guardedChildLeast Q L
  let types := K.map encodeTy
  let head := guardedHeadRules cv TV i L G types Qc old
  let select := compiledSelect i L G K Qc Hraw
  let test := compiledStat S K C i Q L path permutation Qc
  let other := lambdaFallback (headOther (typedConstructorFrames (annType F Decl)))
  have both := exact_OpenSelectedJoinedRawWindows s base Tg V TV baseM leaf other ctx ty q w r original
  have markOff := otherRoot 0 1 4 (by decide) ctx ty q w r payload [part] frame packing
  have lowerOff := otherRoot 1 0 4 (by decide) ctx ty q w r payload [part] frame packing
  have selectOff := otherRoot 2 3 4 (by decide) ctx ty q w r payload [part] frame packing
  have copyOff := otherRoot 3 0 4 (by decide) ctx ty q w r payload [part] frame packing
  have headed : D B Γ (programGraph head (suc z) xs) :=
    exact_GuardedHeadRulesForward cv TV i L G types Qc old B α Γ xs original
      (.inl markOff) (.inl lowerOff) (.inl copyOff)
  have passed : D B Γ (programGraph middle (suc z) xs) :=
    (exact_SelectRawOpen cv TV select head B α Γ xs).2 headed (.inl selectOff)
  have onRoot : D B Γ (programGraph rootTest (suc z) ![q,w,r]) :=
    inputsTransport rootTest (suc z) ![q,rootWitnessTerm payload,r] ![q,w,r]
      (fun j => Fin.cases ⟨refl q⟩
        (Fin.cases (envelope.map symm) (Fin.cases ⟨refl r⟩ (fun k => Fin.elim0 k))) j)
      (rootReports (body := B) (Γ := Γ) q payload r).1
  have trigger := exact_RawRootAtFromReports 4 1 B α Γ ctx ty q w r payload onRoot frame guard
  let P := unary cv (suc z) ctx
  let goal := programGraph wrapped (suc z) xs
  apply formulaCases P goal
  · let Δ := P :: Γ
    have context : D B Δ P := hyp
    have actual := exact_OpenStatCompiledRoot S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers tvOK ranks mark lower installed B α Δ ctx ty q w r payload
      (wk guard) (wk held) (wk both.1) (wk both.2) context
    exact (exact_StatRawOpen cv TV test middle B α Δ xs).2 (wk passed) (.inr ⟨wk trigger,actual⟩)
  · exact outOfContext cv TV test middle ctx ty q w r
      (show D B (P.not :: Γ) P.not from hyp) (wk passed)

#print axioms exact_OpenCommonStatReattachment

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2
