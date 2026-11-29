module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoAuxParentProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Type the physical rebuilt application from the same two smaller images.
Frozen target SHA-256 `9d4c02cabe8a6024f9be907097513c03789fa48c30baa1904f420e3efcb5da87`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof
  (selectedBiAuxType exact_OpenBiAuxTypeEvidence)
open NumberedWindowInternalLiteralCoveredMemoAuxParentProof (exact_OpenCoveredMemoAuxParent)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (exact_OpenJoinedAuxiliaryParent exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalAuxMeasureOpenDataProof (bothChildBounds)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_JoinedAuxiliaryChildren)
open Paper16AccessibilityMilestoneStructuralStackMatrixApplicationProofV2 (exact_MatrixApplicationCases)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingTargetsV1

attribute [local irreducible] programGraph

theorem exact_AuxiliaryMatrixTypingStep : AuxiliaryMatrixTypingStep := by
  intro s base T V TV baseM bound B α Γ input depth src dst dom cod fn arg image raw Q
    source computed smaller
  let goal := NumberedWindowInternalSparsePassWindowTargets.windowAt Q dst cod image
  apply exact_MatrixApplicationCases bound B α Γ input depth dom cod fn arg image goal computed
  intro β j Δ f a keep stepF stepA shell
  let c := src.relabel j
  let d := dst.relabel j
  let domain := dom.relabel j
  let codomain := cod.relabel j
  let funSrc := fn.relabel j
  let argSrc := arg.relabel j
  let rawSrc := auxiliaryTerm domain codomain funSrc argSrc
  let rawDst := auxiliaryTerm domain codomain f a
  let Tg := selectedBiAuxType s T TV
  have atSource := renameInto source j Δ keep
  simp only [windowRename,raw,auxiliaryRename] at atSource
  have original := exact_JoinedAuxiliaryChildren s base Tg V TV baseM B β Δ c domain
    codomain funSrc argSrc atSource
  have covered := ((exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM c codomain rawSrc).mp atSource).2
  obtain ⟨proof⟩ := exact_OpenCoveredMemoAuxParent (measuredStrictCover V TV baseM) s base Tg
    (unitAuxSyntax V TV) c codomain domain codomain funSrc argSrc covered
  let named := Derivation.conjunctionLeft (Derivation.conjunctionRight proof)
  have fields := exact_OpenBiAuxTypeEvidence s T TV domain codomain
    ⟨Derivation.conjunctionLeft named⟩ ⟨Derivation.conjunctionRight named⟩
  obtain ⟨funSmall,argSmall⟩ := bothChildBounds (body := B) (Γ := Δ) domain codomain funSrc argSrc
  have typedF := smaller β j Δ funSrc (rawCons domain codomain) f keep funSmall original.1 stepF
  have typedA := smaller β j Δ argSrc domain a keep argSmall original.2.1 stepA
  have rebuilt := (exact_OpenJoinedAuxiliaryParent s base Tg V TV baseM d domain codomain f a
    fields typedF typedA).1
  simp only [goal,windowRename]
  exact inputsTransport Q (suc z) ![d,codomain,rawDst] ![d,codomain,image.relabel j]
    (fun i => Fin.cases ⟨refl d⟩ (Fin.cases ⟨refl codomain⟩
      (Fin.cases (shell.map symm) (fun k => Fin.elim0 k))) i) rebuilt

#print axioms exact_AuxiliaryMatrixTypingStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryTypingProofV1
