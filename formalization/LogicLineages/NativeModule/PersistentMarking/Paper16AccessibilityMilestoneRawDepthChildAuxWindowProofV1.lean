module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoAuxParentProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof

/-! Exact inversion of both physical window programs.
Target SHA-256 `757dfbc34a143e9558b77913cd832fb107f2d96cf06875ba8317066219eceb0a`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open NumberedWindowInternalLiteralCoveredMemoAuxParentProof (exact_OpenCoveredMemoAuxParent)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (exact_OpenStrictSealedAuxReports)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open Paper16AccessibilityMilestoneRawDepthChildAuxWindowTargetsV1

theorem exact_JoinedAuxiliaryChildWindows : JoinedAuxiliaryChildWindows := by
  intro s base T V TV baseM B α Γ ctx ty dom cod fn arg C Q parent
  let Va := unitAuxSyntax V TV
  let P := auxiliaryTerm dom cod fn arg
  let fnTy := rawCons dom cod
  obtain ⟨sealed, covered⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty P).mp parent
  obtain ⟨result, ⟨strictChildren⟩⟩ :=
    exact_OpenStrictSealedAuxReports C s base T ctx ty dom cod fn arg sealed
  obtain ⟨coveredChildren⟩ :=
    exact_OpenCoveredMemoAuxParent C s base T Va ctx ty dom cod fn arg covered
  let strictWindows := Derivation.conjunctionRight strictChildren
  let coveredWindows := Derivation.conjunctionRight (Derivation.conjunctionRight coveredChildren)
  let fnCovered := Derivation.conjunctionLeft (Derivation.conjunctionLeft coveredWindows)
  let argCovered := Derivation.conjunctionLeft (Derivation.conjunctionRight coveredWindows)
  obtain ⟨fnFacts⟩ := exact_OpenCoveredMemoObservations C s base T Va ctx fnTy fn ⟨fnCovered⟩
  obtain ⟨argFacts⟩ := exact_OpenCoveredMemoObservations C s base T Va ctx dom arg ⟨argCovered⟩
  let fnCover := Derivation.conjunctionLeft fnFacts
  let argCover := Derivation.conjunctionLeft argFacts
  let rawWindow := strictAuxWindow base T
  have fnSealed := (exact_OpenSealedWindow C s rawWindow ctx fnTy fn).2
    ⟨Derivation.conjunctionLeft strictWindows⟩ ⟨fnCover⟩
  have argSealed := (exact_OpenSealedWindow C s rawWindow ctx dom arg).2
    ⟨Derivation.conjunctionRight strictWindows⟩ ⟨argCover⟩
  exact ⟨result,
    (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx fnTy fn).mpr ⟨fnSealed, ⟨fnCovered⟩⟩,
    (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx dom arg).mpr ⟨argSealed, ⟨argCovered⟩⟩,
    ⟨fnCover⟩, ⟨argCover⟩⟩

#print axioms exact_JoinedAuxiliaryChildWindows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1
